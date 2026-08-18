import type { TaggedText } from '@leanprover/infoview-api';
import {
  leanGeometryText,
  studentFacingGeometryCode,
  studentFacingGeometryText,
} from '../src/studentFacing';

function flatten<T>(tt: TaggedText<T>): string {
  if ('text' in tt) return tt.text;
  if ('append' in tt) return tt.append.map(flatten).join('');
  if ('tag' in tt) return flatten(tt.tag[1]);
  return '';
}

describe('student-facing geometry notation', () => {
  test('formats distance pairs in plain text', () => {
    expect(studentFacingGeometryText(
      'distance {A, B}ᵤ = distance {A, C}ᵤ',
    )).toBe('distance (A, B) = distance (A, C)');
  });

  test('does not rewrite unrelated braces', () => {
    expect(studentFacingGeometryText('x ∈ {A, B}')).toBe('x ∈ {A, B}');
  });

  test('converts editable distance notation back to Lean', () => {
    expect(leanGeometryText(
      'distance (A, B) = distance (A, C)',
    )).toBe('distance {A, B}ᵤ = distance {A, C}ᵤ');
  });

  test('formats text split across tags and preserves their metadata', () => {
    const aInfo = { subexprPos: '/a' };
    const bInfo = { subexprPos: '/b' };
    const fmt: TaggedText<typeof aInfo> = {
      append: [
        { text: 'distance {' },
        { tag: [aInfo, { text: 'A' }] },
        { text: ', ' },
        { tag: [bInfo, { text: 'B' }] },
        { text: '}ᵤ' },
      ],
    };

    const result = studentFacingGeometryCode(fmt);
    expect(flatten(result)).toBe('distance (A, B)');
    if (!('append' in result)) throw new Error('expected append node');
    expect(result.append[1]).toEqual({ tag: [aInfo, { text: 'A' }] });
    expect(result.append[3]).toEqual({ tag: [bInfo, { text: 'B' }] });
  });
});
