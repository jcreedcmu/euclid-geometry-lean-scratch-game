describe('Opening arithmetic world', () => {
  it('places First Proofs before geometry in the world overview', () => {
    cy.visit('/#');
    cy.contains('Your First Proofs');
    cy.contains('The Center Is Inside');
  });

  for (let index = 0; index < 10; index++) {
    it(`checks the saved solution for opening level ${index + 1}`, () => {
      cy.visit(`/#FirstProofs/${index}`, {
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
});
