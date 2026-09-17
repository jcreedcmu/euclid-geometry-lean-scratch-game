import * as fs from 'node:fs';
import * as path from 'node:path';
import * as Blockly from 'blockly';

import { defineBlocks, isGeometryName } from '../src/blocks';
import { workspaceToLean } from '../src/workspaceToLean';

describe('authored Euclid solutions', () => {
  test('object names follow the point/line/circle convention', () => {
    expect(isGeometryName('point', 'A')).toBe(true);
    expect(isGeometryName('point', 'A₁')).toBe(true);
    expect(isGeometryName('point', 'a')).toBe(false);
    expect(isGeometryName('line', 'l')).toBe(true);
    expect(isGeometryName('line', 'L')).toBe(false);
    expect(isGeometryName('circle', 'α')).toBe(true);
    expect(isGeometryName('circle', 'c')).toBe(false);
  });

  test('the Euclid I.1 boss solution deserializes in Blockly', () => {
    defineBlocks();
    const solutionPath = path.resolve(process.cwd(), 'EuclidGame/solutions/EuclidI1__1.json');
    const savedState = JSON.parse(fs.readFileSync(solutionPath, 'utf8'));
    // A headless Workspace cannot instantiate the SVG-only outer lemma block,
    // so exercise the exact proof chain that App.graftSolutionBody inserts.
    const proof = savedState.blocks.blocks[0].inputs.LEMMA_PROOF.block;
    const state = { blocks: { languageVersion: 0, blocks: [proof] } };
    const workspace = new Blockly.Workspace();

    expect(() => Blockly.serialization.workspaces.load(state, workspace)).not.toThrow();
    const blocks = workspace.getAllBlocks(false);
    expect(blocks.map(block => block.type)).toEqual([
      'euclid_construct_circle',
      'prop',
      'prop',
      'prop',
      'euclid_construct_circle',
      'prop',
      'prop',
      'prop',
      'euclid_circle_intersection',
      'prop',
      'prop',
      'prop',
      'euclid_center_inside',
      'prop',
      'prop',
      'euclid_center_inside',
      'prop',
      'euclid_choose_triangle_vertex',
      'prop',
      'prop',
      'prop',
      'tactic_use',
      'prop',
      'euclid_equal_radii',
      'prop',
      'prop',
      'prop',
      'euclid_equal_radii',
      'prop',
      'prop',
      'prop',
      'euclid_finish_equilateral',
    ]);

    const radiusBlock = blocks.find(block =>
      block.type === 'euclid_equal_radii' && block.getFieldValue('FACT') === 'hACAB');
    const left = radiusBlock?.getField('LEFT');
    expect(left?.getValue()).toBe('distance {A, C}ᵤ');
    expect(left?.getText()).toBe('distance (A, C)');
    left?.setValue('distance (X, Y)');
    expect(left?.getValue()).toBe('distance {X, Y}ᵤ');
    expect(radiusBlock?.getInputTargetBlock('CENTER_FACT')?.getFieldValue('PROP_NAME')).toBe('hAα');
    expect(radiusBlock?.getInputTargetBlock('POINT1_FACT')?.getFieldValue('PROP_NAME')).toBe('hCα');
    expect(radiusBlock?.getInputTargetBlock('POINT2_FACT')?.getFieldValue('PROP_NAME')).toBe('hBα');
    const secondRadiusBlock = blocks.find(block =>
      block.type === 'euclid_equal_radii' && block !== radiusBlock);
    const secondRadiusFact = secondRadiusBlock?.getFieldValue('FACT');
    expect(secondRadiusFact).toBeTruthy();

    const centerInside = blocks.find(block =>
      block.type === 'euclid_center_inside' &&
      block.getInputTargetBlock('CENTER_FACT')?.getFieldValue('PROP_NAME') === 'hAα');
    expect(centerInside?.outputConnection).not.toBeNull();
    expect(centerInside?.previousConnection).toBeNull();
    expect(centerInside?.getInputTargetBlock('CENTER_FACT')?.type).toBe('prop');

    const circle = blocks.find(block =>
      block.type === 'euclid_construct_circle' && block.getFieldValue('CIRCLE') === 'α');
    expect(circle?.getInputTargetBlock('CENTER')?.getFieldValue('PROP_NAME')).toBe('A');
    expect(circle?.getInputTargetBlock('POINT')?.getFieldValue('PROP_NAME')).toBe('B');
    expect(circle?.getInputTargetBlock('NE')?.getFieldValue('PROP_NAME')).toBe('hAB');

    const intersection = blocks.find(block =>
      block.type === 'euclid_circle_intersection' && block.getFieldValue('FACT') === 'hαβ');
    expect(intersection?.getInputTargetBlock('CIRCLE1')?.getFieldValue('PROP_NAME')).toBe('α');
    expect(intersection?.getInputTargetBlock('CIRCLE2')?.getFieldValue('PROP_NAME')).toBe('β');
    expect(intersection?.getInputTargetBlock('POINT1')?.getFieldValue('PROP_NAME')).toBe('A');
    expect(intersection?.getInputTargetBlock('POINT1_ON_2')?.getFieldValue('PROP_NAME')).toBe('hAβ');
    expect(intersection?.getInputTargetBlock('POINT2')?.getFieldValue('PROP_NAME')).toBe('B');
    expect(intersection?.getInputTargetBlock('POINT2_ON_1')?.getFieldValue('PROP_NAME')).toBe('hBα');

    const chooseIntersection = blocks.find(block =>
      block.type === 'euclid_choose_triangle_vertex' && block.getFieldValue('POINT') === 'C');
    expect(chooseIntersection?.getFieldValue('POINT')).toBe('C');
    expect(chooseIntersection?.getInputTargetBlock('INTER')?.getFieldValue('PROP_NAME')).toBe('hαβ');

    const { leanCode } = workspaceToLean(savedState);
    expect(leanCode).toContain(
      'choose β hBβ hAβ using circle_of_ne (A := B) (B := A) (by\n' +
      '    solve_by_elim [hAB, Ne.symm (hAB)])',
    );
    expect(leanCode).toContain(
      'circlesinter_of_inside_on_circle (A := A) (B := B) hBα hAβ (inside_circle_of_center hAα) (inside_circle_of_center hBβ)',
    );
    expect(leanCode).toContain('choose C hCα hCβ using point_of_circlesinter hαβ');
    expect(leanCode).toContain(
      'have hACAB : distance {A, C}ᵤ = distance {A, B}ᵤ := by',
    );
    expect(leanCode).toContain(
      `have ${secondRadiusFact} : distance {B, C}ᵤ = `,
    );
    expect(leanCode).toContain('use_only C');
    expect(leanCode).toContain(`apply And.intro hACAB ${secondRadiusFact}`);
  });

  test('the Foundations onboarding solution explicitly supplies all three inputs', () => {
    const solutionPath = path.resolve(process.cwd(), 'EuclidGame/solutions/Foundations__1.json');
    const savedState = JSON.parse(fs.readFileSync(solutionPath, 'utf8'));

    expect(workspaceToLean(savedState).leanCode).toContain('use_only l, hAl, hBl');
  });

  test('the line-construction solution moved to Foundations level 2', () => {
    const solutionPath = path.resolve(process.cwd(), 'EuclidGame/solutions/Foundations__2.json');
    const savedState = JSON.parse(fs.readFileSync(solutionPath, 'utf8'));
    const proof = savedState.blocks.blocks[0].inputs.LEMMA_PROOF.block;

    expect(proof.type).toBe('euclid_construct_line');
    expect(savedState.blocks.blocks[0].fields.THEOREM_NAME).toBe('Foundations_2');
  });
});
