return function(H,net,identityIndex){
 const tip="e768c5b48702faa91f19655cfb655d4b40c98bc8",tree="4b02a9217562718c2bead3994754f2f2181e845d";
 const profile="research/orbit196/nongrowth-windows/source-history/predecessor-and-four-row-profiles";
 const automata="research/automata/actual196-folded-dfa/source-history/guarded-word-and-width-results";
 const rules=[
 ["research/checkpoints/actual196-continuity/external",profile+"/dependency-recovery/fast-inverse","exact dependency source/object transport"],
 ["research/checkpoints/actual196-even-middle-verification",profile+"/same-row-even-middle","conditional same-row nongrowing center transport"],
 ["research/checkpoints/actual196-four-history-o-sixth",profile+"/four-row-history/sixth-column-cover","conditional two-arm sixth-column cover"],
 ["research/checkpoints/actual196-four-history-tail-eighteen",profile+"/four-row-history/tail-eighteen","five retained coupled predecessor alternatives"],
 ["research/checkpoints/actual196-four-history-tail-nine-extension",profile+"/four-row-history/tail-nine-extension","conditional six-column profiles and width bounds"],
 ["research/checkpoints/actual196-four-history-tail-nine",profile+"/four-row-history/tail-nine-exclusions","two excluded five-column oldest-row profiles"],
 ["research/checkpoints/actual196-o-eleven-verification",profile+"/eleven-prefix-exclusions","frozen 29-file source/evidence archive"],
 ["research/checkpoints/actual196-o-three-p-parents",profile+"/three-prefix-predecessors","conditional miniature and remaining predecessor profiles"],
 ["research/checkpoints/actual196-p5-growing-parents",profile+"/all-time-three-column-exclusions","frozen 442-file source/evidence archive, two literal orbit prefix exclusions"],
 ["research/checkpoints/actual196-p9-growing-grandparents",profile+"/nine-ten-ten-nine/grandparents","same-row growing grandparents"],
 ["research/checkpoints/actual196-p9-profile-limits",profile+"/nine-ten-ten-nine/profile-limits","width exclusions and conditional profile constraints"],
 ["research/checkpoints/actual196-p9-q-classification",profile+"/nine-ten-ten-nine/classification","necessary predecessor classification and saved-rank cuts"],
 ["research/checkpoints/actual196-p9-q-survivors",profile+"/nine-ten-ten-nine/survivors","remaining conditional predecessor profiles"],
 ["research/checkpoints/actual196-q-prefix-completions",profile+"/predecessor-local-completions","explicit local completions do not assert orbit membership"],
 ["research/checkpoints/actual196-q18-r-parents",profile+"/eighteen-one-nine-zero/predecessors","same-row necessary predecessor classification"],
 ["research/checkpoints/researcher531",profile+"/publication-and-recovery","historical fifteen-module receipt index and ownership observations"],
 ["research/checkpoints/actual196-padded-aliases",automata+"/equal-length-reset-obstructions","equal-length substitutes and bounded guard refinements"],
 ["research/checkpoints/folded-dfa-196-fusion/compact-terminal-search",automata+"/compact-terminal-search","compact closure computations with unresolved global certificate"],
 ["research/checkpoints/folded-mixed-guard",automata+"/mixed-word-guards","positive-length mixed-word necessary constraints under explicit guards"],
 ["research/checkpoints/letter18-schema-obstruction",automata+"/letter-eighteen-insertion","frozen fixed-horizon insertion obstruction archive"],
 ["research/checkpoints/physical-width-196",automata+"/physical-row-width","fixed-state physical width bounds, no passing certificate"],
 ["research/checkpoints/seed18-image",automata+"/seed-eighteen-image","entry obstruction and conditional regular-guard results"]
 ].sort((a,b)=>b[0].length-a[0].length);
 const basenameMap={"FINAL528.md":"UPPER_CERTIFICATE.original.md","FINAL528.sha256":"UPPER_CERTIFICATE.sha256.original","filter528-labels.json":"carry-guard-labels.json","filter528.dfa":"carry-guard-filter.dfa","micro528.dfa":"minimal-carry-guard.dfa","providers528.json":"dependency-providers.json","receipt528.py":"record_dependency_receipts.py.original"};
 const ids=new Map(identityIndex.records.map(r=>[r.identity.git_blob,r.identity]));
 const rows=[];for(const op of net.operations.filter(o=>o.path.startsWith("research/"))){let dest,rule;
  if(op.path==="research/checkpoints/folded-dfa-196-fusion/README.md"){dest=automata+"/original-publication/README.original.md";rule="literal final original publication guide";}
  else if(op.path==="research/checkpoints/folded-dfa-196-fusion/SHA256SUMS"){dest=automata+"/original-publication/SHA256SUMS.original";rule="literal final original checksum list";}
  else {const r=rules.find(r=>op.path.startsWith(r[0]+"/"));if(!r)throw Error("Unmapped original "+op.path);let suffix=op.path.slice(r[0].length+1),bits=suffix.split("/"),base=bits.pop();base=basenameMap[base]||base;if(base==="README.md")base="README.original.md";else if(/\.(py|sh)$/.test(base))base+=".original";bits.push(base);dest=r[1]+"/"+bits.join("/");rule=r[2];}
  const id=ids.get(op.after.sha);if(!id||id.bytes!==op.after.size)throw Error("Original identity missing");
  rows.push({original:{commit:tip,tree,path:op.path,mode:op.after.mode,...id},destination:dest,after:{mode:op.after.mode,...id},classification:"literal-archival-payload",subject_scope:rule,source_to_current:null});
 }
 if(new Set(rows.map(r=>r.destination)).size!==rows.length)throw Error("Destination collision");
 return{schema:"p196-main32-fixed-subject-routing-v1",original_tip:tip,original_tree:tree,profile_root:profile,automata_root:automata,rules:rules.map(([original_prefix,canonical_prefix,scope])=>({original_prefix,canonical_prefix,scope})),basename_map:basenameMap,rows,qualifications:["All source bytes and modes are literal; only placement changes.","Historical Python/shell reproduction files are inert .original snapshots. Reconstruct exact original paths in an isolated original-source checkout before any future execution.","All Lean inputs already end .lean.in and stay outside the active tree.","Original receipt statuses, failures and mathematical assumptions remain literal; no current native acceptance is inferred.","Source-mode duplicate files at distinct historical paths preserve distinct role/receipt coordinates rather than dropping provenance rows."],actual_candidate:null,actual_tree:null};
}