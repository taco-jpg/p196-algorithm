# Recovery of absent accepted build objects

Historical mathematical acceptance remains unchanged: sourcee3/run51552516458 (11/38) 和 source206/run51565808739 (10/40). Reconciliation92bb/run51568244842 validated bothsource cohorts 和 the exact21module/sixregistry delta, then failed at exactcache restore. It ran no Lean build or replay. Diagnostic5495/run51568984150 reproduced the miss 和 collected read-only repository cache/artifact metadata.

The complete metadata at10:49:00UTC lists11cacheentries, none with this lane'swindow/494839 keys. This establishes their currentabsence, not the cause of removal. Successful206cacheupload1422598857bytes at10:30:55UTC is documented in its original joblog. Oldaccepted-run artifacts contain receipts, not the .lake build objects.

Recovery therefore uses a surviving main dependency cache. It makes no owned-module acceptance claim from thatcache, inventories actual objects/traces/savedledger entries, preserves originalsource/receipt checks, 和 runs the UNCHANGED canonical21module/78endpoint gate. Only actualexact historical object+trace+ledger matches are candidates for reuse; no acceptance key is manufactured or seeded. Missing objects must be reconstructed 和 replayed. A complete immutable buildartifact is uploaded after success so mainpublication 和 later runs can recover the actual objects without another loss.

Metadata sourceartifact17760786762 (run51568984150), ZIPdigest a6d3bb20043f00532d941dff53c04b0da580f99ee2e8f19f2fe881b1d34d9302. Exact JSONSHA 560e7b71ada8e00964b7323f64ec36bb10f83463dff9612fe6b3a8049e48f95a. Mainpublication remains pending successful reconciliation; original acceptedtheorems remain established.
