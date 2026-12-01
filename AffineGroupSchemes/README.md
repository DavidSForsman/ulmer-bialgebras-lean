# AffineGroupSchemes

Affine group schemes over a field. Their category is Barr-exact, as Corollary 6.11 cites; `MainTheorem.lean` records the main theorem of another paper of the author, *On the Semi-Abelianness of Affine Group Schemes*.

The paper's proofs use it in Section 6 ([`paper/paper.pdf`](../paper/paper.pdf)).

References in the [bibliography](../references.bib): [Takeuchi1972].

## Modules

- [Effectivity of internal equivalence relations of affine group schemes](CoexactEffective.lean)
- [A reflexive relation of affine group schemes is a Hopf module](CoexactHopfModule.lean)
- [The kernel of the quotient morphism is a normal Hopf ideal](CoexactNormal.lean)
- [Coexactness from the effectivity of equivalence relations, and from Takeuchi's Theorem 4.3](CoexactOfCoeffective.lean)
- [A reflexive relation of affine group schemes is the kernel pair of its quotient](CoexactPushout.lean)
- [The quotient of a reflexive relation by the first projection](CoexactQuotient.lean)
- [The difference morphism of a reflexive relation of affine group schemes](CoexactSetup.lean)
- [Coexactness of the category of commutative Hopf algebras](CoexactTheorem.lean)
- [Faithfully flat morphisms are pushout-stable injections](FaithfullyFlatPushout.lean)
- [Bijective morphisms of Hopf algebras are isomorphisms](HopfBijectiveIso.lean)
- [Coregularity of the category of commutative Hopf algebras](HopfCoregular.lean)
- [Corestriction along an injective morphism of Hopf algebras](HopfCorestriction.lean)
- [Surjectivity of injective Hopf epimorphisms](HopfEpiSurjectiveGen.lean)
- [The image of a morphism of Hopf algebras is the equalizer of its cokernel pair](HopfEqualizer.lean)
- [Finite colimits of commutative Hopf algebras](HopfFiniteColimits.lean)
- [Commutative Hopf algebras are the same thing as affine group schemes](HopfGrpEquiv.lean)
- [The image of a morphism of commutative Hopf algebras over a field](HopfImage.lean)
- [Pushouts of commutative Hopf algebras are tensor products](HopfPushout.lean)
- [Regular monomorphisms of commutative Hopf algebras](HopfRegularMono.lean)
- [The factorization system of surjections and injections on commutative Hopf algebras](HopfSurjInjSystem.lean)
- [The main theorem of *On the Semi-Abelianness of Affine Group Schemes* (Theorem 3.15 there)](MainTheorem.lean)
- [Commutative von Neumann regular rings, and localization](VonNeumannRegular.lean)
- [Faithful flatness over von Neumann regular base rings, without hypotheses](VonNeumannRegularUnconditional.lean)
