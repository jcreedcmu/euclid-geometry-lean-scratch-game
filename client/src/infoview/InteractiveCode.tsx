import * as React from 'react';
import type { CodeWithInfos, SubexprInfo, TaggedText } from '@leanprover/infoview-api';
import { studentFacingFunctionCode, studentFacingGeometryCode } from '../studentFacing';

export interface InteractiveCodeProps {
  fmt: CodeWithInfos;
  onSubexprClick?: (info: SubexprInfo) => void;
  functionNames?: string[];
}

/**
 * Renders CodeWithInfos (TaggedText<SubexprInfo>) as React elements.
 *
 * TaggedText is a recursive structure:
 * - { text: string } - plain text
 * - { append: TaggedText[] } - concatenation of children
 * - { tag: [T, TaggedText] } - tagged subexpression with metadata
 */
export function InteractiveCode({ fmt, onSubexprClick, functionNames = [] }: InteractiveCodeProps): React.ReactElement {
  const displayFmt = studentFacingFunctionCode(studentFacingGeometryCode(fmt), functionNames);
  return <span className="interactive-code">{renderTaggedText(displayFmt, onSubexprClick, 0)}</span>;
}

function renderTaggedText(
  tt: TaggedText<SubexprInfo>,
  onSubexprClick: ((info: SubexprInfo) => void) | undefined,
  key: number
): React.ReactNode {
  if ('text' in tt) {
    return tt.text;
  }

  if ('append' in tt) {
    return (
      <React.Fragment key={key}>
        {tt.append.map((child, i) => renderTaggedText(child, onSubexprClick, i))}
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
        {renderTaggedText(content, onSubexprClick, 0)}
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
