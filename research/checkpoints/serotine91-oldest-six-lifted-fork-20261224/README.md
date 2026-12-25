# Oldest six-column lifted fork

Status: SAVED-CACHE COMPUTATION; Lean source in progress, no native acceptance.

The six current prefixes [18,16,13,5,15,w], w=4,13,5,14,6,15, have four unique saved nongrowing predecessor rows. Their sixth-coordinate chains are respectively (1,0,0,9), (6,3,1,10), (2,1,0,9), (6,3,1,10), (2,1,0,9), (7,3,1,10). All complete low/high-port records are preserved.

At the next older edge, the sixth9 row admits the sixteen original five-prefix candidates with sixth3 or12. The sixth10 row admits the same sixteen with sixth4 or13. Of these64 full six-prefix sources,54 have complete saved acyclic predecessor closures of rank at most6. Their256-node union has239 distinct edges and271 port records. None of its nodes is already covered by the compared accepted194/101 five trees or EarlierSix91 six tree. The remaining10 sources project to [10,2,8,14,15], [10,11,8,5,6], [10,11,8,5,15].

All data came from the previously saved30,000-node six cache. No inverse or orbit query was made. saved_subset.json preserves273 complete chain/closure nodes; boundary_paths.json retains complete rows along explicit paths to missing cache records. These open paths are computational obstructions, not physical-orbit witnesses.

A rank at most6 excludes a source at age at least7; that source is five steps before the displayed F row and eight steps before the focused current row. The sufficient focused age threshold is15. The intended transport must preserve SAME canonical rows and their actual widths; it still requires Lean verification.
