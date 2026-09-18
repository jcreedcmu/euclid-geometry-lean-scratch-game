describe('Distance before constructions', () => {
  it('starts with apply without a diagram, then introduces constructions in World 2', () => {
    cy.visit('/#CenterInside/0');
    cy.get('.modal-close').click();
    cy.contains('Apply a given fact');
    cy.contains('.proof-incomplete', 'Proof incomplete', { timeout: 90000 });
    cy.contains('Euclidean construction').should('not.exist');
    cy.contains('button', 'Show Solution').click();
    cy.contains('.proof-complete', 'Proof complete', { timeout: 90000 });
    cy.visit('/#IntersectingCircles/0');
    cy.get('.modal-close').click();
    cy.contains('Use a given circle');
    cy.contains('Euclidean construction', { timeout: 90000 });
    cy.contains('button', 'Show Solution').click();
    cy.contains('.proof-complete', 'Proof complete', { timeout: 90000 });
    cy.visit('/#IntersectingCircles/1');
    cy.get('.modal-close').click();
    cy.contains('Construct a circle');
    cy.contains('Euclidean construction', { timeout: 90000 });
    cy.contains('button', 'Show Solution').click();
    cy.contains('.proof-complete', 'Proof complete', { timeout: 90000 });
  });
});
