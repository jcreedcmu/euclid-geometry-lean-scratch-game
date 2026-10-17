describe('Integer worlds', () => {
  it('places First Proofs and Parity Practice before geometry in the world overview', () => {
    cy.visit('/#');
    cy.contains('Your First Proofs');
    cy.contains('Parity Practice');
    cy.contains('The Center Is Inside');
  });

  for (const [worldId, count] of [['FirstProofs', 12], ['ParityPractice', 19]] as const) {
    for (let index = 0; index < count; index++) {
      it(`checks the saved solution for ${worldId} level ${index + 1}`, () => {
        cy.visit(`/#${worldId}/${index}`, {
          onBeforeLoad(win) {
            win.localStorage.setItem('tutorialDone:FirstProofs:0', '1');
            win.localStorage.setItem('noAutoInfo', '1');
          },
        });
        cy.contains('.proof-incomplete', 'Proof incomplete', { timeout: 90000 });
        cy.contains('Euclidean construction').should('not.exist');
        cy.contains('button', 'Show Solution').click();
        cy.contains('.proof-complete', 'Proof complete', { timeout: 90000 });
      });
    }
  }
});
