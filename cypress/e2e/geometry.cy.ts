describe('JSXGraph proof tools', () => {
  const board = (win: any) => Object.values(win.JXG.boards)[0] as any;
  const point = (b: any, name: string) => b.objectsList.find((o: any) => o.name === name);
  it('moves point labels independently, limits their distance, and follows the point', () => {
    cy.visit('/#IntersectingCircles/1');
    cy.get('.modal-close').click();
    cy.get('.geometry-toolbar button[aria-label="Circle"]', { timeout: 90000 }).should('be.enabled');
    cy.window().then((win: any) => {
      const b = board(win), p = point(b, 'A'), label = p.label;
      const original = [p.X(), p.Y()];
      expect(label.visProp.fixed).eq(false);
      label.setPosition(win.JXG.COORDS_BY_USER, [p.X() + 200 / b.unitX, p.Y()]);
      b.update(); label.triggerEventHandlers(['drag'], []);
      expect([p.X(), p.Y()]).deep.eq(original);
      const dx = (label.X() - p.X()) * b.unitX;
      const dy = (label.Y() - p.Y()) * b.unitY;
      expect(Math.hypot(dx, dy)).closeTo(55, 0.001);
      p.setPosition(win.JXG.COORDS_BY_USER, [p.X(), p.Y() + 1]);
      b.update(); p.triggerEventHandlers(['drag'], []);
      expect((label.X() - p.X()) * b.unitX).closeTo(dx, 0.001);
      expect((label.Y() - p.Y()) * b.unitY).closeTo(dy, 0.001);
    });
  });
  it('gates the circle tool, selects its inputs, and creates a populated Blockly block', () => {
    cy.visit('/#IntersectingCircles/1');
    cy.get('.modal-close').click();
    cy.get('.geometry-toolbar button[aria-label="Circle"]', { timeout: 90000 }).should('be.enabled').click();
    cy.window().then(win => point(board(win), 'A').triggerEventHandlers(['down'], []));
    cy.contains('.geometry-message', 'Choose a point on the circle');
    cy.window().then(win => point(board(win), 'A').triggerEventHandlers(['down'], []));
    cy.contains('.geometry-message', 'First prove A ≠ A');
    cy.window().then(win => point(board(win), 'B').triggerEventHandlers(['down'], []));
    cy.get('.geometry-block-handle').should('contain', 'center A, through B').trigger('mousedown', { button: 0, clientX: 600, clientY: 300 });
    cy.get('body').trigger('pointermove', { clientX: 500, clientY: 300 }).trigger('pointerup', { clientX: 500, clientY: 300 });
    cy.window().then((win: any) => {
      const blocks = win.workspace.getAllBlocks(false);
      const circle = blocks.find((b: any) => b.type === 'euclid_construct_circle');
      expect(circle.getInputTargetBlock('NE').getFieldValue('PROP_NAME')).eq('hAB');
      const lemma = blocks.find((b: any) => b.type === 'lemma');
      lemma.getInput('LEMMA_PROOF').connection.connect(circle.previousConnection);
    });
    cy.get('.geometry-toolbar button[aria-label="Circle"]').should('be.enabled');
    cy.window().should((win: any) => expect(point(board(win), 'α')).to.exist);
    cy.window().then((win: any) => {
      const b = board(win), a = point(b, 'A'), p = point(b, 'B'), c = point(b, 'α');
      p.setPosition(win.JXG.COORDS_BY_USER, [3, 1]); b.update();
      p.triggerEventHandlers(['drag'], []);
      expect(c.Radius()).closeTo(a.Dist(p), 0.0001);
      expect(p.X()).closeTo(3, 0.0001);
      const label = c.label, anchor = c.getLabelAnchor().usrCoords;
      const geometryBefore = [a.X(), a.Y(), p.X(), p.Y(), c.Radius()];
      expect(label.visProp.fixed).eq(false);
      label.setPosition(win.JXG.COORDS_BY_USER, [anchor[1] + 150 / b.unitX, anchor[2]]);
      b.update(); label.triggerEventHandlers(['drag'], []);
      expect(Math.hypot((label.X() - anchor[1]) * b.unitX, (label.Y() - anchor[2]) * b.unitY)).closeTo(55, 0.001);
      expect([a.X(), a.Y(), p.X(), p.Y(), c.Radius()]).deep.eq(geometryBefore);
      p.setPosition(win.JXG.COORDS_BY_USER, [a.X(), a.Y()]); b.update();
      p.triggerEventHandlers(['drag'], []);
      expect(p.X()).closeTo(3, 0.0001);
    });
  });
  it('offers the line tool only after the line construction unlocks', () => {
    cy.visit('/#IntersectingCircles/3');
    cy.get('.modal-close').click();
    cy.contains('.geometry-toolbar button', 'Line', { timeout: 90000 }).should('be.enabled').click();
    cy.window().then(win => point(board(win), 'A').triggerEventHandlers(['down'], []));
    cy.window().then(win => point(board(win), 'B').triggerEventHandlers(['down'], []));
    cy.get('.geometry-block-handle').should('contain', 'line l through A and B').trigger('mousedown', { button: 0, clientX: 600, clientY: 300 });
    cy.get('body').trigger('pointermove', { clientX: 500, clientY: 300 }).trigger('pointerup', { clientX: 500, clientY: 300 });
    cy.window().then((win: any) => {
      const blocks = win.workspace.getAllBlocks(false);
      const line = blocks.find((b: any) => b.type === 'euclid_construct_line');
      const lemma = blocks.find((b: any) => b.type === 'lemma');
      lemma.getInput('LEMMA_PROOF').connection.connect(line.previousConnection);
    });
    cy.window().should(win => expect(point(board(win), 'l')).to.exist);
    cy.window().then((win: any) => {
      const b = board(win), p = point(b, 'B'), line = point(b, 'l');
      p.setPosition(win.JXG.COORDS_BY_USER, [2, 2]); b.update();
      p.triggerEventHandlers(['drag'], []);
      expect(line.point2.X()).closeTo(2, 0.0001);
      expect(line.point2.Y()).closeTo(2, 0.0001);
    });
  });
  it('retains the completed triangle and recomputes its intersection when a parent moves', () => {
    cy.visit('/#EuclidI1/0');
    cy.get('.modal-close').click();
    cy.contains('.proof-incomplete', 'Proof incomplete', { timeout: 90000 });
    cy.contains('button', 'Show Solution').click();
    cy.contains('.proof-complete', 'Proof complete', { timeout: 90000 });
    cy.window().should(win => expect(point(board(win), 'C')).to.exist);
    cy.get('.geometry-toolbar button[aria-label="Move"]').click();
    cy.window().then((win: any) => {
      const b = board(win), a = point(b, 'A'), p = point(b, 'B'), c = point(b, 'C');
      const before = [c.X(), c.Y()];
      p.setPosition(win.JXG.COORDS_BY_USER, [2.5, 1]); b.update();
      p.triggerEventHandlers(['drag'], []);
      expect(c.Dist(a)).closeTo(a.Dist(p), 0.0001);
      expect(c.Dist(p)).closeTo(a.Dist(p), 0.0001);
      expect([c.X(), c.Y()]).not.deep.eq(before);
    });
    cy.screenshot('jsxgraph-equilateral');
  });
});
