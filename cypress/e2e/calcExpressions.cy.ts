describe('Round calc expressions', () => {
  for (const reversedCalc of [false, true]) it(`handles reversed distance in ${reversedCalc ? 'the final apply' : 'a calc justification'}`, () => {
    cy.visit('/#CenterInside/5');
    cy.get('.modal-close').click();
    cy.contains('.proof-incomplete', 'Proof incomplete', { timeout: 90000 });
    cy.window().then((win: any) => {
      const ws = win.workspace;
      const make = (type: string, fields: Record<string, string> = {}) => {
        const b = ws.newBlock(type); b.initSvg();
        for (const [k, v] of Object.entries(fields)) b.setFieldValue(v, k);
        b.render(); return b;
      };
      const plug = (b: any, key: string, child: any) => b.getInput(key).connection.connect(child.outputConnection);
      const prop = (name: string) => make('prop', { PROP_NAME: name });
      const distance = (a: string, b: string) => {
        const d = make('euclid_distance'); plug(d, 'POINT1', prop(a)); plug(d, 'POINT2', prop(b)); return d;
      };
      const self = make('euclid_dist_self', { FACT: 'hAA' }); plug(self, 'POINT', prop('A'));
      const pos = make('euclid_dist_pos', { FACT: 'hpos' });
      plug(pos, 'POINT1', prop('B')); plug(pos, 'POINT2', prop('A')); plug(pos, 'NE', prop('hAB'));
      const calc = make('tactic_calc', { NAME: 'hcompare', REL_0: 'EQ' });
      calc.loadExtraState({ bubbleCounts: [0, 0] }); calc.setFieldValue('LT', 'REL_1');
      plug(calc, 'LHS', distance('A', 'A')); plug(calc, 'RHS_0', make('term_zero'));
      plug(calc, 'RHS_1', reversedCalc ? distance('B', 'A') : distance('A', 'B'));
      plug(calc, 'CONCLUDE_0_0', prop('hAA')); plug(calc, 'CONCLUDE_1_0', prop('hpos'));
      const apply = make('tactic_apply'); plug(apply, 'ARG', prop('hcompare'));
      self.nextConnection.connect(pos.previousConnection); pos.nextConnection.connect(calc.previousConnection);
      calc.nextConnection.connect(apply.previousConnection);
      const lemma = ws.getAllBlocks(false).find((b: any) => b.type === 'lemma');
      lemma.getInput('LEMMA_PROOF').connection.connect(self.previousConnection);
      expect(calc.getField('LHS')).eq(null);
      expect(calc.getInputTargetBlock('RHS_1').type).eq('euclid_distance');
      ws.zoomToFit();
    });
    cy.contains('.proof-complete', 'Proof complete', { timeout: 90000 });
    cy.window().then((win: any) => {
      const ws = win.workspace;
      ws.setScale(0.6);
      ws.centerOnBlock(ws.getAllBlocks(false).find((b: any) => b.type === 'tactic_calc').id);
    });
    cy.screenshot(`round-calc-expressions-${reversedCalc ? 'reversed-apply' : 'reversed-justification'}`);
  });
});
