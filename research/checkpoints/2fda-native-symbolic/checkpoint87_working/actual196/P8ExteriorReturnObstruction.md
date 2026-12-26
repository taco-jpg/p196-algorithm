# Exact finite exterior laps do not supply fixed-centre regeneration

## Status and exact source

Source-only Lean proposal: P196.P8ExteriorReturnObstruction.
Source: {"blob":"f88d1cd6b64c60f5a3d4bdfad6a08b9d14f831c2","sha256":"e6256dd48c2e91ce389cd911979a647d403f16b6e892f08e7d4c21d5ac1a9f98","bytes":7024}.
Author source/API audit: {"blob":"fc4fc3351ba680005824deaa6b3c7adadff097ce","sha256":"eaba5d0334412a6deb476703a04274a445205c636b21604f903f7c7c8258b69f","bytes":15905}; 41 checks and 13 exact existing source bodies.
Independent review, strict compilation, replay, and endpoint axiom audit remain pending.
No accepted object, workflow, or project source tree was changed.

## Concrete theorem, with actual orbit indices

Let C=[0], and let S(q) be the integer value of the existing P8UniversalPump.template at phase0, reserve q, and centre C.
For every m>0 and every q>=0, choose the single seed n=S(8*m+q+1).
The proposed theorem supplies its exact ordinary decimal trajectory at every i<=8*m:

  orbit(n,i) = val(template(phaseIter(0,i), 8*m+q+1-i, coreIter(0,C,i))).

It also supplies the entire actual canonical digit-list expression, with the actual normalized centre coreDigits, and nonpalindromicity at every such i. These statements reuse existing ordinary-semantics theorems. They are not a scalar simulation or an assumption that each local row can be independently realized.

At the endpoint phaseIter(0,8*m)=0. The exterior cap and periodic block therefore return to phase0 on the same ordinary trajectory. Nevertheless, the actual centre is not C. More strongly, for every r and every T>=6,

  orbit(n,T) != S(r).

The target reserve r is unrestricted. Thus replacing one guessed target width by another does not repair the proposed regeneration.

## Arithmetic reason

The existing template_odd_charge theorem gives

  alternatingSum(template(0,q,[0])) = 48 - 88*q.

The existing value/alternating-sum bridge gives S(q)=4 modulo11 for every q.
The existing foundation theorem gives orbit(n,T)=0 modulo11 for every positive n and every T>=6.
These are statements about exact whole integers, so a late equality with any S(r) is impossible.

The initial centre is symmetric and bounded. This improves the discarded unpublished [0,1] draft, whose lack of symmetry would have provided an additional trivial obstruction. No new charge theorem is claimed: both the charge formula and six-step divisibility law already exist and are imported unchanged.

## Precise inference falsified

An unqualified assertion that arbitrarily long genuine finite protected exterior recurrences force a fixed-centre full return is false. The family above supplies arbitrary finite lengths and forbids the required whole-integer return. There is one fixed seed within each trajectory; the seed is allowed to depend on the requested horizon.

This does not assert that a single seed has all finite horizons in the same fixed template. It does not assert an infinite protected orbit, eventual palindrome, or any new Lychrel integer. It does not refute the established theorem that an actual complete raw return yields an all-width safe certificate.

## Actual196 boundary

The proposed source explicitly proves that orbit(196,k) cannot equal S(q) for k>=6.
Consequently, this counterexample does not settle a residue-filtered actual196 regeneration claim.
It identifies a requirement that a viable argument must retain, rather than removing the actual196 entry obligation.

The next nontrivial case must satisfy the existing centre charge condition. For an odd centre this is alternatingSum(C)=4 modulo11. The singleton [4] meets that necessary condition and, by the existing mass formula, has seed residue2 modulo9. The resulting integer residue is11 modulo99. This is only compatibility with one late196 residue phase; no actual196 equality, return, or ancestry is supplied.

The exact open issue remains a same-orbit full decomposition and regenerative centre condition for actual196, or a justified extraction of a complete cap from a hypothetical first palindrome. Exterior phase return by itself is insufficient. Existing generic return equivalences and local prefix lifting statements are not repeated as new results.

## Provenance and actions

Existing sources were read from immutable main9efee64bcc5b7ff22183df860cf2d1847d2c70f4 and checked by byte length, SHA256, and Git blob identity. Their exact pins and public contracts are in the author audit.
Only bounded text/constant-data inspection, source authoring, immutable Git blob publication, and exact readback occurred. Native, compiler, proof, query, hydrator, controller, and workflow invocation counts are all zero.
