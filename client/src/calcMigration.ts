/** Upgrade saved calc expressions and the old two-point positivity block. */
export function migrateCalcInputs<T>(state: T): T {
  const visit = (value: unknown): unknown => {
    if (Array.isArray(value)) return value.map(visit);
    if (!value || typeof value !== 'object') return value;
    const out: Record<string, unknown> = Object.fromEntries(
      Object.entries(value).map(([key, child]) => [key, visit(child)]),
    );
    if (out.type === 'euclid_dist_pos') {
      const inputs = (out.inputs ?? {}) as Record<string, unknown>;
      if (!inputs.DISTANCE) {
        inputs.DISTANCE = { block: { type: 'euclid_distance', inputs: {
          ...(inputs.POINT1 ? { POINT1: inputs.POINT1 } : {}),
          ...(inputs.POINT2 ? { POINT2: inputs.POINT2 } : {}),
        } } };
        delete inputs.POINT1;
        delete inputs.POINT2;
      }
      out.inputs = inputs;
    }
    if (out.type !== 'tactic_calc') return out;
    const fields = (out.fields ?? {}) as Record<string, unknown>;
    const inputs = (out.inputs ?? {}) as Record<string, unknown>;
    for (const key of Object.keys(fields)) {
      if (key !== 'LHS' && !/^RHS_\d+$/.test(key)) continue;
      if (!(key in inputs)) {
        inputs[key] = { shadow: { type: 'prop', fields: { PROP_NAME: String(fields[key]) } } };
      }
      delete fields[key];
    }
    out.fields = fields;
    out.inputs = inputs;
    return out;
  };
  return visit(state) as T;
}
