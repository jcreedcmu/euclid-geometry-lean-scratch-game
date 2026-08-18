import { useMemo, useState } from 'react';
import type { GeometryRelation, GeometryState } from '../LevelEvaluator';
import { PenroseCanvas } from '../PenroseCanvas';
import dsl from './penrose/euclidean.dsl?raw';
import baseStyle from './penrose/euclidean.sty?raw';
import './GeometryDiagram.css';

type Props = {
  state?: GeometryState;
};

const theme = `
theme {
  color foreground = rgba(0.12,0.14,0.2,1.0)
  color background = rgba(1.0,1.0,1.0,1.0)
  color tooltipBackground = rgba(0.97,0.98,1.0,1.0)
  color tooltipForeground = rgba(0.12,0.14,0.2,1.0)
  color tooltipBorder = rgba(0.33,0.39,0.67,1.0)
}
`;

function describe(relation: GeometryRelation): string {
  const [a, b, c] = relation.args;
  switch (relation.kind) {
    case 'Between': return `${b} lies between ${a} and ${c}`;
    case 'OppSide': return `${b} and ${c} lie on opposite sides of line ${a}`;
    case 'SameSide': return `${b} and ${c} lie on the same side of line ${a}`;
    case 'OnLine': return `${a} lies on line ${b}`;
    case 'OnCircle': return `${a} lies on circle ${b}`;
    case 'InCircle': return `${a} lies inside circle ${b}`;
    case 'CenterCircle': return `${a} is the center of ${b}`;
    case 'CirclesInter': return `${a} and ${b} intersect`;
  }
}

export function GeometryDiagram({ state }: Props) {
  const [hoveredHyp, setHoveredHyp] = useState<string | null>(null);

  const model = useMemo(() => {
    if (!state || state.objects.length === 0) return null;
    const names = new Map<string, string>();
    const lines: string[] = [];
    const embeds = new Map<string, React.ReactNode>();
    const counters = { Point: 0, Line: 0, Circle: 0 };

    for (const object of state.objects) {
      const id = `${object.kind[0]}${counters[object.kind]++}`;
      names.set(object.name, id);
      lines.push(`${object.kind} ${id}`);
      embeds.set(id, <span className="geometry-object-label">{object.name}</span>);
    }

    for (const relation of state.relations) {
      const args = relation.args.map(name => names.get(name));
      if (args.every((arg): arg is string => arg !== undefined)) {
        lines.push(`${relation.kind}(${args.join(', ')})`);
        if (relation.hypId === hoveredHyp) {
          for (const arg of args) lines.push(`Emphasize(${arg})`);
        }
      }
    }

    return { sub: lines.join('\n'), embeds };
  }, [state, hoveredHyp]);

  if (!model) return null;

  return (
    <details className="geometry-panel" open>
      <summary>Sample Euclidean realization</summary>
      <p className="geometry-disclaimer">The picture illustrates the context; only Lean proves it.</p>
      <div className="geometry-canvas">
        <PenroseCanvas
          trio={{ dsl, sty: baseStyle + theme, sub: model.sub }}
          embedNodes={model.embeds}
          maxOptSteps={10000}
        />
      </div>
      {state && state.relations.length > 0 && (
        <div className="geometry-facts" aria-label="Diagram facts">
          {state.relations.map(relation => (
            <button
              key={relation.hypId}
              type="button"
              onMouseEnter={() => setHoveredHyp(relation.hypId)}
              onMouseLeave={() => setHoveredHyp(null)}
              title="Hover to highlight the related diagram objects"
            >
              <code>{relation.hypName}</code>: {describe(relation)}
            </button>
          ))}
        </div>
      )}
    </details>
  );
}
