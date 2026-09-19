import { useEffect, useId, useMemo, useRef, useState } from 'react';
import type * as React from 'react';
import JXG from 'jsxgraph';
import { faHandPointer } from '@fortawesome/free-solid-svg-icons';
import type { GeometryState } from '../LevelEvaluator';
import type { SerializedBlock, SerializedWorkspace } from '../workspaceToLean';
import { buildScene, distinctProof } from './scene';
import { geometryTools } from './tools';
import './GeometryDiagram.css';

type Props = {
  state?: GeometryState; world: string; level: number;
  workspace?: SerializedWorkspace; allowedBlocks?: string[];
  busy: boolean; complete: boolean;
  onBlockDrag: (block: SerializedBlock, e: React.MouseEvent) => void;
};
type Element = JXG.Point | JXG.Line | JXG.Circle;
const EPS = 0.015;
const LABEL_RADIUS = 55; // Screen pixels: labels stay close at any board scale.

export function GeometryDiagram(props: Props) {
  const id = `geometry-${useId().replace(/:/g, '')}`;
  const positions = useRef(new Map<string, [number, number]>());
  const labelOffsets = useRef(new Map<string, [number, number]>());
  const pointElements = useRef(new Map<string, JXG.Point>());
  const selectableElements = useRef(new Map<string, Element>());
  const lastState = useRef<GeometryState | undefined>(undefined);
  const [toolId, setToolId] = useState<string>();
  const [selected, setSelected] = useState<string[]>([]);
  const [message, setMessage] = useState('Drag a free point to move the construction.');
  const [prepared, setPrepared] = useState<{ block: SerializedBlock; label: string }>();
  const state = props.state ?? (props.complete ? lastState.current : undefined);
  useEffect(() => { if (props.state) lastState.current = props.state; }, [props.state]);
  const tool = geometryTools.find(t => t.id === toolId);
  const tools = geometryTools.filter(t => !props.allowedBlocks || props.allowedBlocks.includes(t.blockType));
  const scene = useMemo(() => state ? buildScene(props.world, props.level, state, props.workspace) : [], [props.world, props.level, state, props.workspace]);
  const signature = JSON.stringify({ scene, objects: state?.objects, relations: state?.relations });
  const live = useRef({ state, tool, selected, busy: props.busy });
  live.current = { state, tool, selected, busy: props.busy };
  const cancel = () => { setToolId(undefined); setSelected([]); setPrepared(undefined); setMessage('Drag a free point to move the construction.'); };
  useEffect(() => {
    const onKey = (e: KeyboardEvent) => { if (e.key === 'Escape') cancel(); };
    document.addEventListener('keydown', onKey);
    return () => document.removeEventListener('keydown', onKey);
  }, []);
  useEffect(() => { setPrepared(undefined); setSelected([]); }, [props.state]);

  useEffect(() => {
    if (!state?.objects.length) return;
    const board = JXG.JSXGraph.initBoard(id, {
      boundingbox: [-7, 5, 7, -5], axis: false, grid: false,
      showCopyright: false, showNavigation: false, showInfobox: false, keepaspectratio: true,
      pan: { enabled: false }, zoom: { wheel: false, needShift: true }, resize: { enabled: true, throttle: 100 },
    });
    const elements = new Map<string, Element>();
    const getPoint = (n: string) => elements.get(n) as JXG.Point;
    const signed = (l: JXG.Line, p: JXG.Point) =>
      (l.point2.X() - l.point1.X()) * (p.Y() - l.point1.Y()) - (l.point2.Y() - l.point1.Y()) * (p.X() - l.point1.X());
    // A point on a circle can cause JSXGraph to emit `down` for both the point
    // and the circle beneath it. Consume a native press only after finding an
    // eligible object, so one press advances a construction tool exactly once.
    let handledPress: Event | undefined;
    const click = (name: string, event?: Event) => {
      const { state: current, tool: active, selected: chosen, busy } = live.current;
      if (!active || !current || busy) return;
      if (event && handledPress === event) return;
      if (active.eligible && !active.eligible(chosen, name, current)) {
        const error = active.id === 'intersection'
          ? chosen.length < 2
            ? 'Choose a circle.'
            : 'Choose a point.'
          : chosen.length === 0
            ? `There is no checked circle centered at ${name}.`
            : chosen.length === 1
              ? `There is no checked circle centered at ${chosen[0]} and passing through ${name}.`
              : `${name} is not proved to lie on the same circle as ${chosen[1]}.`;
        setMessage(error);
        return;
      }
      if (event) {
        handledPress = event;
        queueMicrotask(() => { if (handledPress === event) handledPress = undefined; });
      }
      const next = [...chosen, name];
      if (next.length < active.prompts.length) {
        live.current.selected = next;
        setSelected(next); setMessage(active.prompts[next.length]); setPrepared(undefined);
      } else {
        const result = active.prepare(next, current);
        if (typeof result === 'string') { setMessage(result); return; }
        live.current.selected = [];
        setPrepared(result); setSelected([]); setMessage('Drag the construction block below into your proof.');
      }
    };
    board.suspendUpdate();
    let pending = [...scene];
    while (pending.length) {
      const before = pending.length;
      pending = pending.filter(n => {
        if ('parents' in n && n.parents.some(p => !elements.has(p))) return true;
        if (n.kind === 'intersection' && n.side?.some(p => !elements.has(p))) return true;
        const attrs = { name: n.hidden ? '' : n.name, visible: !n.hidden, withLabel: !n.hidden, strokeWidth: 4, highlightStrokeWidth: 5,
          label: { fixed: false, offset: labelOffsets.current.get(n.name) ?? [10, 10] as [number, number] } };
        let element: Element;
        if (n.kind === 'free') {
          element = board.create('point', positions.current.get(n.name) ?? n.xy, { ...attrs, size: 4, fixed: n.hidden, strokeColor: '#3451a4', fillColor: '#3451a4' });
        } else if (n.kind === 'circle') {
          element = board.create('circle', n.parents.map(p => elements.get(p)), { ...attrs, strokeColor: '#40658b', fillOpacity: 0, fixed: true });
        } else if (n.kind === 'line') {
          const a = getPoint(n.parents[0]), b = getPoint(n.parents[1]);
          const other = n.parents[0] === n.parents[1]
            ? board.create('point', [() => a.X() + 1, () => a.Y()], { visible: false }) : b;
          if (other !== b) a.addChild(other);
          element = board.create('line', [a, other], { ...attrs, strokeColor: '#40658b', fixed: true });
        } else if (n.kind === 'intersection') {
          const parents = n.parents.map(p => elements.get(p));
          if (!n.side) element = board.create('intersection', [...parents, n.branch], { ...attrs, size: 4, fixed: true });
          else {
            const first = board.create('intersection', [...parents, 0], { visible: false });
            const second = board.create('intersection', [...parents, 1], { visible: false });
            const l = elements.get(n.side[0]) as JXG.Line, ref = getPoint(n.side[1]);
            const pick = () => signed(l, first) * signed(l, ref) > 0 ? first : second;
            element = board.create('point', [() => pick().X(), () => pick().Y()], { ...attrs, size: 4, fixed: true });
          }
        } else if (n.kind === 'oncircle') {
          const xy = positions.current.get(n.name) ?? n.xy;
          element = board.create('glider', [xy[0], xy[1], elements.get(n.parents[0])], {
            ...attrs, size: 4, fixed: false, strokeColor: '#3451a4', fillColor: '#3451a4',
          });
        } else if (n.kind === 'inside') {
          const a = getPoint(n.parents[0]), b = getPoint(n.parents[1]);
          element = board.create('point', [() => a.X() + (b.X() - a.X()) * 0.4, () => a.Y() + (b.Y() - a.Y()) * 0.4], { ...attrs, size: 4, fixed: true });
        } else {
          const l = elements.get(n.parents[0]) as JXG.Line, ref = getPoint(n.parents[1]);
          const coords = () => {
            const a = l.point1, b = l.point2;
            const dx = b.X() - a.X(), dy = b.Y() - a.Y(), norm = Math.hypot(dx, dy) || 1;
            const side = signed(l, ref) >= 0 ? 1 : -1;
            const offset = side * (n.opposite ? -1 : 1) * 2;
            return [(a.X() + b.X()) / 2 - dy / norm * offset, (a.Y() + b.Y()) / 2 + dx / norm * offset];
          };
          element = board.create('point', [() => coords()[0], () => coords()[1]], { ...attrs, size: 4, fixed: true });
        }
        elements.set(n.name, element);
        if ('parents' in n) for (const parent of n.parents) elements.get(parent)?.addChild(element);
        if (n.kind === 'intersection' && n.side) for (const parent of n.side) elements.get(parent)?.addChild(element);
        const object = !n.hidden ? state.objects.find(o => o.name === n.name) : undefined;
        if (object?.kind === 'Point') {
          pointElements.current.set(n.name, element as JXG.Point);
          selectableElements.current.set(n.name, element);
          element.on('down', (event: Event) => click(n.name, event));
        } else if (object?.kind === 'Circle') {
          selectableElements.current.set(n.name, element);
          element.on('down', (event: Event) => click(n.name, event));
        }
        if (!n.hidden) {
          const label = element.label;
          if (label) {
            label.rendNode.style.cursor = 'grab';
            label.on('drag', () => {
              // Public JSXGraph method omitted from its bundled element typings.
              const anchor = (element as Element & { getLabelAnchor(): JXG.Coords }).getLabelAnchor().usrCoords;
              let dx = (label.X() - anchor[1]) * board.unitX;
              let dy = (label.Y() - anchor[2]) * board.unitY;
              const distance = Math.hypot(dx, dy);
              if (distance > LABEL_RADIUS) {
                dx *= LABEL_RADIUS / distance;
                dy *= LABEL_RADIUS / distance;
                label.setPosition(JXG.COORDS_BY_USER, [anchor[1] + dx / board.unitX, anchor[2] + dy / board.unitY]);
                board.update();
              }
              labelOffsets.current.set(n.name, [dx, dy]);
            });
          }
        }
        return false;
      });
      if (before === pending.length) break;
    }
    board.unsuspendUpdate();
    const missing = state.objects.filter(o => !elements.has(o.name)).map(o => o.name);
    if (missing.length) setMessage(`No construction dependency available for: ${missing.join(', ')}.`);
    const valid = () => [...elements.values()].every(e => !(e instanceof JXG.Circle) || e.Radius() > EPS) && state.relations.every(r => {
      const es = r.args.map(a => elements.get(a));
      if (es.some(e => !e)) return true;
      if (r.kind === 'Distinct') return (es[0] as JXG.Point).Dist(es[1] as JXG.Point) > EPS;
      if (r.kind === 'OnCircle') {
        const c = es[1] as JXG.Circle;
        return Math.abs((es[0] as JXG.Point).Dist(c.center) - c.Radius()) < EPS;
      }
      if (r.kind === 'InCircle') {
        const c = es[1] as JXG.Circle;
        return (es[0] as JXG.Point).Dist(c.center) < c.Radius() - EPS;
      }
      if (r.kind === 'CirclesInter') {
        const a = es[0] as JXG.Circle, b = es[1] as JXG.Circle;
        const d = a.center.Dist(b.center);
        return d > Math.abs(a.Radius() - b.Radius()) + EPS && d < a.Radius() + b.Radius() - EPS;
      }
      if (r.kind === 'OffLine') return Math.abs(signed(es[1] as JXG.Line, es[0] as JXG.Point)) > EPS;
      if (r.kind === 'SameSide' || r.kind === 'OppSide') {
        const product = signed(es[0] as JXG.Line, es[1] as JXG.Point) * signed(es[0] as JXG.Line, es[2] as JXG.Point);
        return r.kind === 'SameSide' ? product > EPS : product < -EPS;
      }
      return true;
    });
    for (const n of scene) if ((n.kind === 'free' || n.kind === 'oncircle') && !n.hidden && elements.has(n.name)) {
      const p = getPoint(n.name);
      let accepted: [number, number] = [p.X(), p.Y()];
      p.on('drag', () => {
        board.update();
        if (live.current.tool || !valid()) { p.setPosition(JXG.COORDS_BY_USER, accepted); board.update(); }
        else { accepted = [p.X(), p.Y()]; positions.current.set(n.name, accepted); }
      });
    }
    return () => { pointElements.current.clear(); selectableElements.current.clear(); JXG.JSXGraph.freeBoard(board); };
    // The serialized graph is the effect key, not unrelated workspace changes.
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [signature, id]);

  useEffect(() => {
    for (const [name, element] of selectableElements.current) {
      const active = geometryTools.find(t => t.id === toolId);
      const eligible = state && active?.eligible
        ? active.eligible(selected, name, state)
        : toolId === 'circle' && selected.length && state
          ? !!distinctProof(state, selected[0], name)
          : true;
      const selectedIndex = selected.indexOf(name);
      const intersectionSelectionColor = toolId === 'intersection'
        ? selectedIndex === 0 || selectedIndex === 2 ? '#c94a42'
          : selectedIndex === 1 || selectedIndex === 3 ? '#2f73b8'
            : undefined
        : undefined;
      const color = intersectionSelectionColor ?? (selectedIndex >= 0 ? '#e89313' : !eligible ? '#9ca3af' : toolId ? '#17804d' : '#3451a4');
      // Selection is governed by the current tool step, not JSXGraph's draw
      // order. An ineligible circle beneath a point (or point above a circle)
      // must not receive the pointer event at all.
      element.rendNode.style.pointerEvents = toolId && !eligible ? 'none' : 'auto';
      element.setAttribute(element instanceof JXG.Circle
        ? { strokeColor: color, highlightStrokeColor: color }
        : { fillColor: color, strokeColor: color });
    }
  }, [toolId, selected, signature]);

  if (!state?.objects.length) return null;
  return <section className="geometry-panel" aria-label="Interactive geometry">
    <strong>Euclidean construction</strong>
    <div className="geometry-toolbar" role="toolbar" aria-label="Geometry tools">
      <button type="button" className="geometry-icon-tool" aria-label="Move" title="Move — drag points and labels" aria-pressed={!tool} onClick={cancel}>
        <svg viewBox={`0 0 ${faHandPointer.icon[0]} ${faHandPointer.icon[1]}`} aria-hidden="true" focusable="false">
          <path fill="currentColor" d={typeof faHandPointer.icon[4] === 'string' ? faHandPointer.icon[4] : faHandPointer.icon[4].join(' ')} />
        </svg>
      </button>
      {tools.map(t => <button type="button" key={t.id} aria-label={t.label} className={t.id === 'circle' || t.id === 'intersection' || t.id === 'radii' ? 'geometry-icon-tool' : undefined} aria-pressed={toolId === t.id}
        disabled={!state || props.busy || props.complete || !t.available(state)}
        title={t.id === 'circle' ? 'Circle — choose center and point; requires a proved inequality'
          : t.id === 'intersection' ? 'Circle intersection — choose two circles and two points; you provide the incidence proofs'
          : t.id === 'radii' ? 'Equal radii — choose a center and two checked points on one circle'
            : 'Construct a line through two points'}
        onClick={() => { setToolId(t.id); setSelected([]); setPrepared(undefined); setMessage(t.prompts[0]); }}>
        {t.id === 'circle' ? <svg viewBox="0 0 32 32" aria-hidden="true" focusable="false">
          <circle cx="16" cy="16" r="12" fill="none" stroke="currentColor" strokeWidth="2" />
          <path d="M16 16 L25.6 8.8" fill="none" stroke="currentColor" strokeWidth="2" />
          <circle cx="16" cy="16" r="2" fill="currentColor" />
        </svg> : t.id === 'intersection' ? <svg viewBox="0 0 32 32" aria-hidden="true" focusable="false">
          <path d="M2 32 A30 30 0 0 1 32 2" fill="none" stroke="#2f73b8" strokeWidth="2.8" strokeLinecap="round" />
          <path d="M-8 2 A30 30 0 0 1 22 32" fill="none" stroke="#c94a42" strokeWidth="2.8" strokeLinecap="round" />
        </svg> : t.id === 'radii' ? <svg viewBox="0 0 32 32" aria-hidden="true" focusable="false">
          <circle cx="16" cy="16" r="12" fill="none" stroke="currentColor" strokeWidth="2" />
          <path d="M16 16 L7.5 7.5 M16 16 L27.2 20.3" fill="none" stroke="currentColor" strokeWidth="2.4" />
          <circle cx="16" cy="16" r="2" fill="currentColor" />
        </svg> : t.label}
      </button>)}
    </div>
    <div id={id} className="jxgbox geometry-board" />
    <p className="geometry-message" role="status">{message}{selected.length ? ` Selected: ${selected.join(', ')}.` : ''}</p>
    {prepared && !props.busy && !props.complete && <button type="button" className="geometry-block-handle"
      onMouseDown={e => { e.preventDefault(); props.onBlockDrag(prepared.block, e); setPrepared(undefined); setToolId(undefined); }}>
      Drag block: {prepared.label}
    </button>}
    <p className="geometry-disclaimer">Move the picture to explore; Lean checks every construction.</p>
  </section>;
}
