import * as blockly from 'blockly';
import { Field, FieldConfig } from 'blockly';
import { dispatchMarkerClick, GoalPositionMarker } from './goalMarker';
import { PILL_WIDTH, PILL_HEIGHT, createPill, updatePill, flashPillError } from './pill';

export type ProofStatus = 'unknown' | 'complete' | 'incomplete';

/** Gap (px) between the marker pill and the status decoration to its right. */
const DECORATION_GAP = 4;
const SORRY_WIDTH = 46;
const SORRY_FILL = '#ffeb3b';
const SORRY_STROKE = '#f9a825';
const COMPLETE_FILL = '#43a047';
const COMPLETE_SELECTED_FILL = '#2e7d32';
const COMPLETE_STROKE = '#1b5e20';

type StatusDecoration = { text: string; fill: string };

/** The text decoration drawn to the right of the pill, conveying good/bad. */
const STATUS_DECORATION: Record<ProofStatus, StatusDecoration> = {
  complete: { text: '✓', fill: '#2e7d32' }, // successful proof
  incomplete: { text: 'sorry', fill: '#3d3200' }, // unfinished proof
  unknown: { text: '', fill: 'rgba(0,0,0,0)' }, // nothing yet
};

/**
 * Proof-position marker: complete/unknown states use the shared selectable
 * marker pill, while an incomplete proof is shown as one bright-yellow `sorry`
 * badge. The custom renderer centers the field on the statement notch above.
 */
export class FieldProofStatus extends Field<string> implements GoalPositionMarker {
  private status_: ProofStatus = 'unknown';
  private pill_: SVGRectElement | null = null;
  private decoration_: SVGTextElement | null = null;
  // Goal-position-marker state.
  private target_ = '';
  private selected_ = false;

  EDITABLE = false;
  SERIALIZABLE = false;

  constructor() {
    super(Field.SKIP_SETUP);
  }

  protected initView(): void {
    this.pill_ = createPill(this.fieldGroup_ as SVGGElement);
    this.decoration_ = blockly.utils.dom.createSvgElement(
      blockly.utils.Svg.TEXT,
      {
        'x': String(PILL_WIDTH + DECORATION_GAP),
        'y': String(PILL_HEIGHT / 2),
        'dominant-baseline': 'central',
        'text-anchor': 'start',
        'font-weight': 'bold',
        'font-size': '12',
        'pointer-events': 'none',
      },
      this.fieldGroup_,
    ) as SVGTextElement;
    this.redraw_();
  }

  private redraw_(): void {
    if (this.pill_) {
      if (this.status_ === 'incomplete') {
        this.pill_.setAttribute('width', String(SORRY_WIDTH));
        this.pill_.setAttribute('fill', SORRY_FILL);
        this.pill_.setAttribute('stroke', SORRY_STROKE);
      } else if (this.status_ === 'complete') {
        this.pill_.setAttribute('width', String(PILL_WIDTH));
        this.pill_.setAttribute(
          'fill',
          this.selected_ ? COMPLETE_SELECTED_FILL : COMPLETE_FILL,
        );
        this.pill_.setAttribute('stroke', COMPLETE_STROKE);
      } else {
        this.pill_.setAttribute('width', String(PILL_WIDTH));
        updatePill(this.pill_, this.selected_);
      }
    }
    if (this.decoration_) {
      const d = STATUS_DECORATION[this.status_];
      this.decoration_.textContent = d.text;
      this.decoration_.setAttribute('fill', d.fill);
      if (this.status_ === 'incomplete') {
        this.decoration_.setAttribute('x', String(SORRY_WIDTH / 2));
        this.decoration_.setAttribute('text-anchor', 'middle');
      } else {
        this.decoration_.setAttribute('x', String(PILL_WIDTH + DECORATION_GAP));
        this.decoration_.setAttribute('text-anchor', 'start');
      }
    }
  }

  setStatus(status: ProofStatus): void {
    const widthChanged = (this.status_ === 'incomplete') !== (status === 'incomplete');
    this.status_ = status;
    this.redraw_();
    if (widthChanged) (this.getSourceBlock() as blockly.BlockSvg | null)?.render();
  }

  getStatus(): ProofStatus {
    return this.status_;
  }

  getTarget(): string {
    return this.target_;
  }

  setSelected(selected: boolean): void {
    this.selected_ = selected;
    this.redraw_();
  }

  /** Briefly flash the pill with the shared red error glow. */
  flashError(): void {
    if (this.pill_) flashPillError(this.pill_);
  }

  isClickable(): boolean {
    return true;
  }

  protected showEditor_(): void {
    const block = this.getSourceBlock();
    dispatchMarkerClick(block ? block.id : '', this.target_);
  }

  getSize(): blockly.utils.Size {
    return new blockly.utils.Size(
      this.status_ === 'incomplete' ? SORRY_WIDTH : PILL_WIDTH,
      PILL_HEIGHT,
    );
  }

  protected get size_(): blockly.utils.Size {
    return this.getSize();
  }

  protected set size_(_newValue: blockly.utils.Size) {
    // Fixed size — ignore external resize attempts.
  }

  protected updateSize_(): void {
    // Fixed size, nothing to recompute.
  }

  saveState(): null {
    return null;
  }

  loadState(_state: unknown): void {
    // Status/selection are ephemeral, not serialized.
  }

  static fromJson(options: FieldConfig): FieldProofStatus {
    const field = new FieldProofStatus();
    field.target_ = (options as { target?: string }).target ?? '';
    return field;
  }
}

blockly.fieldRegistry.register('field_proof_status', FieldProofStatus);
