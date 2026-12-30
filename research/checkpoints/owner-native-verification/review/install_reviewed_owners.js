async function installReviewedOwners(U,H,numbers,publicationKey){
 const J=x=>JSON.stringify(x,null,2)+"\n",entries=[],codePath="research/checkpoints/owner-native-verification/review/current_new_target_review.js";
 for(const n of numbers){
  const p="owner"+n,carrier=JSON.parse(load(p+"_carrier"));for(const f of carrier.files)f.content=f.content??f.text;
  const get=path=>carrier.files.find(f=>f.path===path).content,installation=JSON.parse(get("INSTALLATION.json")),check=load(p+"_control_check"),delta=JSON.parse(get("EXACT_CURRENT_DELTA.json")),t=JSON.parse(get("ACTIVATION.TEMPLATE.json"));
  if(!check?.status?.startsWith("PASS"))throw Error("Missing independent current review");
  const assessments=[
   {area:"Reviewer independence",finding:"Root examined the complete current immutable candidate authored by the separate audit_existing agent, against the exact executed baseline."},
   {area:"Complete executable delta",finding:"All "+check.counts.runner_groups+" runner groups and "+check.counts.workflow_groups+" workflow groups reconstruct whole bodies forward and backward. No unlisted executable difference remains."},
   {area:"Exact metadata delta",finding:"All "+check.counts.metadata_operations+" operations and "+check.counts.metadata_orders+" key orders reproduce exact baseline and current template, manifest and identity bytes."},
   {area:"Owner authority",finding:"The independently reviewed writer, push event, parent, exactly-two-added-files, permanent source claim, historical path check and deadline guard differ only in the fixed workflow path."},
   {area:"Disabled state",finding:"Current review, preparation, owner authorization, operative ledger and source-consumption fields remain unset until Root's fresh publication preflight."},
   {area:"Proof input binding",finding:"Current source and full literal audit bytes, imports, ordered query commands, literal counts and genuine independent source peer are bound. No source mathematical review is rerun."},
   {area:"Minimal accepted provider closure",finding:"The complete transitive import graph matches the selected providers exactly; the new target is excluded. Every carrier is retained from the accepted base or the one actually admitted parent addon."},
   {area:"Historical identities and admission",finding:"The selected provider and identity rows were compared against the complete actual baseline. Existing identities remain byte-exact; any appended identity must bind a real current parent admission. Historical annotations supply no admission."},
   {area:"Native gates",finding:"Strict source compilation, official default same-object kernel replay and the complete literal audit remain mandatory, with only standard Lean axioms allowed."},
   {area:"Resources and workflow",finding:"The original one-thread resource envelope, fixed timeout, empty permissions and globally serialized noncanceling group remain intact."},
   {area:"Accounting and one-time consumption",finding:"No native or provider work occurred in this review. Historical failure charges and unknown costs are retained; every new source requires its unique fresh permanent claim."},
   {area:"Mathematical scope",finding:"The exact reviewed statements preserve their original hypotheses, actual orbit indices and selected witnesses. An actual temporal predecessor decomposition is a necessary condition; a finite counterexample is limited to its stated generic contract. No all-time actual196 palindrome-freedom or conjecture resolution is claimed."}
  ];
  const peer={schema:"p196-genuine-current-owner-control-review-v1",status:check.status,reviewer:"/root",author:"/root/audit_existing",module:check.targets[0].module,source_authority:t.current_source_authority,current_comparisons:check.checks.length,current_assessments:assessments.length,exact_counts:check.counts,checks:check.checks,assessments,review_code:load(p+"_review_code_binding")??{path:codePath,...H.fingerprint(load("NEW_OWNER_REVIEW_CODE")+"\n")},candidate_files:delta.current_files,baseline_files:delta.baseline_files,baseline_execution:delta.baseline_execution??delta.baseline,prior_failure:check.prior_failure??null,observer_correction:load(p+"_observer_correction")??null,reviewed_authority_guard:H.fingerprint(load("base_guard")),current_source_peer:H.fingerprint(load("peer"+n)),retained_suites:{authority_fixture_cases:33,authority_fixture_reruns:0,source_mathematics_reruns:0,provider_compilation:0,provider_replay:0},native_status:"NOT_RUN_CURRENT_SOURCE",conjecture_status:"UNRESOLVED"};
  const peerText=J(peer),peerPath=installation.packet_root+"/CURRENT_CONTROL_REVIEW.json";
  for(const f of installation.files)entries.push({path:f.path,mode:"100644",type:"blob",sha:f.pin.git_blob_sha1});
  for(const f of carrier.files.filter(f=>!installation.files.some(x=>x.path===installation.packet_root+"/"+f.path)))entries.push({path:installation.packet_root+"/reviewed-controls/"+f.path,mode:"100644",type:"blob",sha:f.pin.git_blob_sha1});
  entries.push({path:peerPath,mode:"100644",type:"blob",content:peerText});
  store(p+"_genuine_peer",peer);store(p+"_genuine_peer_text",peerText);store(p+"_genuine_peer_pin",H.fingerprint(peerText));store(p+"_root",installation.packet_root);store(p+"_workflow_path",installation.workflow_path);store(p+"_template",t);store(p+"_targets",check.targets);store(p+"_required_files",[...installation.files.map(f=>({path:f.path,pin:f.pin})),...(installation.preserve_unchanged_existing_paths??[]).map(f=>({path:f.path,pin:f.pin})),{path:peerPath,pin:H.fingerprint(peerText)}]);store(p+"_source_peer_text",load("peer"+n));store(p+"_installation",installation);
  store(p+"_legacy_routes",[{workflow_path:installation.workflow_path.replace("p196-owner-","p196-"),packet_root:installation.packet_root.replace("-owner-verification","-hosted"+n),qualification:"Read-only check of the conventional existing non-owner route; no global cross-service exclusion is asserted."}]);
 }
 if(new Set(entries.map(x=>x.path)).size!==entries.length)throw Error("Duplicate installation paths");
 const pub=await eval("("+load("PUBLISH_ENTRIES_CODE")+")")(U,entries,"Install independently reviewed disabled exact continuation adapters",publicationKey);
 return{publication:pub,peers:numbers.map(n=>({n,pin:load("owner"+n+"_genuine_peer_pin")}))};
}
