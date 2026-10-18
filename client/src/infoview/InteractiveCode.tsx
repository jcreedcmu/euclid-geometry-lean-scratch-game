import * as React from 'react';
import type { CodeWithInfos, SubexprInfo, TaggedText } from '@leanprover/infoview-api';
import { studentFacingFunctionCode, studentFacingGeometryCode } from '../studentFacing';

export interface InteractiveCodeProps {
  fmt: CodeWithInfos;
  onSubexprClick?: (info: SubexprInfo) => void;
  onDefinitionDragStart?: (name: string, e: React.MouseEvent) => void;
  functionNames?: string[];
}

/** Game-defined predicates that players can name in an `unfold` block. */
const DRAGGABLE_DEFINITIONS = [
  'IsEven', 'IsOdd', 'FunLimAt', 'FunCont', 'SeqLim',
  'OppSide', 'SameSidePair', 'Between', 'Equilateral', 'CentersLine', 'OppositeSides',
];

type DefinitionRange = { start: number; end: number; name: string };

function plainText(tt: TaggedText<SubexprInfo>): string {
  if ('text' in tt) return tt.text;
  if ('append' in tt) return tt.append.map(plainText).join('');
  return plainText(tt.tag[1]);
}

function definitionRanges(text: string): DefinitionRange[] {
  const ranges: DefinitionRange[] = [];
  const names = DRAGGABLE_DEFINITIONS.join('|');
  const pattern = new RegExp(`(^|[^\\p{L}\\p{N}_'])(?:${names})(?![\\p{L}\\p{N}_'])`, 'gu');
  for (const match of text.matchAll(pattern)) {
    const name = match[0].slice(match[1].length);
    const start = (match.index ?? 0) + match[1].length;
    ranges.push({ start, end: start + name.length, name });
  }
  return ranges;
}

/**
 * Renders CodeWithInfos (TaggedText<SubexprInfo>) as React elements.
 *
 * TaggedText is a recursive structure:
 * - { text: string } - plain text
 * - { append: TaggedText[] } - concatenation of children
 * - { tag: [T, TaggedText] } - tagged subexpression with metadata
 */
export function InteractiveCode({ fmt, onSubexprClick, onDefinitionDragStart, functionNames = [] }: InteractiveCodeProps): React.ReactElement {
  const displayFmt = studentFacingFunctionCode(studentFacingGeometryCode(fmt), functionNames);
  const ranges = onDefinitionDragStart ? definitionRanges(plainText(displayFmt)) : [];
  const offset = { value: 0 };
  return <span className="interactive-code">{renderTaggedText(displayFmt, onSubexprClick, onDefinitionDragStart, ranges, offset, 0)}</span>;
}

function renderTaggedText(
  tt: TaggedText<SubexprInfo>,
  onSubexprClick: ((info: SubexprInfo) => void) | undefined,
  onDefinitionDragStart: ((name: string, e: React.MouseEvent) => void) | undefined,
  ranges: DefinitionRange[],
  offset: { value: number },
  key: number
): React.ReactNode {
  if ('text' in tt) {
    const start = offset.value;
    const end = start + tt.text.length;
    offset.value = end;
    const overlapping = ranges.filter(r => r.start < end && r.end > start);
    if (overlapping.length === 0) return tt.text;
    const parts: React.ReactNode[] = [];
    let cursor = start;
    for (const range of overlapping) {
      const from = Math.max(cursor, range.start);
      const to = Math.min(end, range.end);
      if (cursor < from) parts.push(tt.text.slice(cursor - start, from - start));
      parts.push(
        <span
          key={`${range.name}-${from}`}
          className="hyp-name draggable-definition"
          title={`Drag ${range.name} into a block`}
          onMouseDown={(e) => {
            e.preventDefault();
            e.stopPropagation();
            onDefinitionDragStart?.(range.name, e);
          }}
          onClick={(e) => e.stopPropagation()}
        >
          {tt.text.slice(from - start, to - start)}
        </span>,
      );
      cursor = to;
    }
    if (cursor < end) parts.push(tt.text.slice(cursor - start));
    return <React.Fragment key={key}>{parts}</React.Fragment>;
  }

  if ('append' in tt) {
    return (
      <React.Fragment key={key}>
        {tt.append.map((child, i) => renderTaggedText(child, onSubexprClick, onDefinitionDragStart, ranges, offset, i))}
      </React.Fragment>
    );
  }

  if ('tag' in tt) {
    const [info, content] = tt.tag;
    const className = getSubexprClassName(info);

    const handleClick = onSubexprClick
      ? (e: React.MouseEvent) => {
          e.stopPropagation();
          onSubexprClick(info);
        }
      : undefined;

    return (
      <span
        key={key}
        className={className}
        onClick={handleClick}
        style={onSubexprClick ? { cursor: 'pointer' } : undefined}
      >
        {renderTaggedText(content, onSubexprClick, onDefinitionDragStart, ranges, offset, 0)}
      </span>
    );
  }

  // Fallback - shouldn't happen with well-formed data
  return null;
}

function getSubexprClassName(_info: SubexprInfo): string {
  // Note: info.diffStatus is available for goal diffing, but we don't use it currently
  return 'subexpr';
}
