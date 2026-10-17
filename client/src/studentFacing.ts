import type { TaggedText } from '@leanprover/infoview-api';

/** Replace implementation-facing geometry notation in plain display text. */
export function studentFacingGeometryText(text: string): string {
  return text.replace(/\bdistance\s*\{([^{}\n]*)\}ᵤ/g, 'distance ($1)');
}

/** Convert the editable student notation back to the term Lean expects. */
export function leanGeometryText(text: string): string {
  return text.replace(/\bdistance\s*\(([^()\n]*)\)/g, 'distance {$1}ᵤ');
}

function flattenTaggedText<T>(tt: TaggedText<T>): string {
  if ('text' in tt) return tt.text;
  if ('append' in tt) return tt.append.map(flattenTaggedText).join('');
  if ('tag' in tt) return flattenTaggedText(tt.tag[1]);
  return '';
}

/**
 * Apply the student-facing distance notation without discarding Lean's tags.
 *
 * A rendered expression is split across many tagged leaves (for example, A
 * and B each carry their own SubexprInfo).  We locate the notation in the
 * flattened text, then edit only the opening brace, closing brace, and
 * subscript in their original leaves.  All interactive metadata survives.
 */
export function studentFacingGeometryCode<T>(tt: TaggedText<T>): TaggedText<T> {
  const flattened = flattenTaggedText(tt);
  const replacements = new Map<number, string>();
  const pattern = /\bdistance\s*\{[^{}\n]*\}ᵤ/g;

  for (const match of flattened.matchAll(pattern)) {
    const start = match.index ?? 0;
    const opening = match[0].indexOf('{');
    const closing = match[0].lastIndexOf('}ᵤ');
    replacements.set(start + opening, '(');
    replacements.set(start + closing, ')');
    replacements.set(start + closing + 1, '');
  }

  if (replacements.size === 0) return tt;

  let offset = 0;
  const rewrite = (node: TaggedText<T>): TaggedText<T> => {
    if ('text' in node) {
      let text = '';
      for (let i = 0; i < node.text.length; i++) {
        text += replacements.has(offset + i)
          ? replacements.get(offset + i)!
          : node.text[i];
      }
      offset += node.text.length;
      return { ...node, text };
    }
    if ('append' in node) {
      return { ...node, append: node.append.map(rewrite) };
    }
    if ('tag' in node) {
      return { ...node, tag: [node.tag[0], rewrite(node.tag[1])] };
    }
    return node;
  };

  return rewrite(tt);
}

/** Parenthesize simple arguments to locally named functions in the infoview.
 * Insert text inside the existing tagged leaves so subexpression interactions
 * continue to refer to the same Lean expressions. */
export function studentFacingFunctionCode<T>(tt: TaggedText<T>, functionNames: string[]): TaggedText<T> {
  if (functionNames.length === 0) return tt;
  const flattened = flattenTaggedText(tt);
  const names = functionNames
    .filter(name => /^[\p{L}_][\p{L}\p{N}_']*$/u.test(name))
    .map(name => name.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'));
  if (names.length === 0) return tt;

  const insertions = new Map<number, string>();
  const pattern = new RegExp(
    `(^|[^\\p{L}\\p{N}_'.])(?:${names.join('|')})[ \\t]+([\\p{L}_][\\p{L}\\p{N}_']*|[0-9]+)(?![\\p{L}\\p{N}_'.])`,
    'gu',
  );
  for (const match of flattened.matchAll(pattern)) {
    const arg = match[2];
    const start = (match.index ?? 0) + match[0].length - arg.length;
    insertions.set(start, '(');
    insertions.set(start + arg.length, ')');
  }
  if (insertions.size === 0) return tt;

  let offset = 0;
  const rewrite = (node: TaggedText<T>): TaggedText<T> => {
    if ('text' in node) {
      let text = '';
      for (const char of node.text) {
        text += (insertions.get(offset) ?? '') + char;
        offset += char.length;
      }
      return { ...node, text };
    }
    if ('append' in node) return { ...node, append: node.append.map(rewrite) };
    if ('tag' in node) return { ...node, tag: [node.tag[0], rewrite(node.tag[1])] };
    return node;
  };
  const rewritten = rewrite(tt);
  const ending = insertions.get(flattened.length);
  return ending ? { append: [rewritten, { text: ending }] } : rewritten;
}
