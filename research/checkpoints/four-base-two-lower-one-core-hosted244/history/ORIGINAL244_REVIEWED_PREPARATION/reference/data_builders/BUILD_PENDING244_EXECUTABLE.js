return function buildPending244(H,B,R,P,S,peerPub) {
 const cp=x=>JSON.parse(JSON.stringify(x));
 const py=x=>x===null?"None":x===true?"True":x===false?"False":Array.isArray(x)?"["+x.map(py).join(",")+"]":typeof x==="object"?"{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+":"+py(v)).join(",")+"}":JSON.stringify(x);
 const old=JSON.parse(B["TARGET_SPECIFICATION.json"]),target=cp(old);
 const commands=s=>s.split("\n").filter(x=>/^#(?:check|print axioms)\b/.test(x));
 const queries=(s,cs)=>{const ns=s.match(/^namespace (.+)$/m)[1];return cs.map(x=>x.startsWith("#check ")?["check",ns+"."+x.slice(7)]:["axioms",ns+"."+x.slice(14)]);};
 Object.assign(target,{module:S.module,source_pin:[P.source.bytes,P.source.sha256],source_git_sha1:P.source.git_blob_sha1,
 source_imports:["OneEightLow111FourLowerFiniteExit"],source_commands:commands(R.source),source_queries:queries(R.source,commands(R.source)),
 audit_pin:[P.audit.bytes,P.audit.sha256],audit_git_sha1:P.audit.git_blob_sha1,audit_imports:[S.module],
 audit_commands:commands(R.audit),audit_queries:queries(R.audit,commands(R.audit)),literal_declarations:2,
 source_review_blob:P.source_peer.git_blob_sha1,source_review_publication:peerPub.commit,source_review_path:peerPub.path,
 source_review_origin:{kind:"immutable_git_blob",repository:"taco-jpg/p196-algorithm",blob_sha:P.source_peer.git_blob_sha1},
 source_review_scope:"Genuine Cap189/21 source peer retained without rerun; full17/17 literals and4+4 outputs. Required repaired242 provider remains unadmitted in this disabled draft; no source-only supplier is treated as accepted.",
 source_origin_publication:peerPub.commit,source_origin_root:"research/checkpoints/four-base-two-lower-one-source244",
 source_status:"SOURCE_ONLY_GENUINELY_REVIEWED_PARENT_ADMISSION_PENDING"});
 const oldSelection=JSON.parse(B["HOSTED_RUNNER.py"].match(/^SELECTED_PROVIDERS = (.+)$/m)[1]);
 const selected=[...oldSelection,"OneEightLow111FourLowerFiniteExit"];
 const physical=B["HOSTED_RUNNER.py"].match(/^PHYSICAL_CUSTODY = .+\nPHYSICAL_CUSTODY_GIT = .+$/m)[0];
 const rg=[
 {label:"explicit pending-donor scope description",before:B["HOSTED_RUNNER.py"].split("\n")[1],after:'"""Disabled sole244 draft;37 admitted providers plus pending repaired242;38-provider closure and fresh Root authority required."""'},
 {label:"current244 packet path",before:'PACKET = "research/checkpoints/four-lower-finite-exit-core-hosted242"',after:'PACKET = "'+S.root+'"'},
 {label:"unresolved actual54-identity pins",before:physical,after:"PHYSICAL_CUSTODY = None\nPHYSICAL_CUSTODY_GIT = None"},
 {label:"prospective exact38 source dependency selection",before:"SELECTED_PROVIDERS = "+JSON.stringify(oldSelection),after:"SELECTED_PROVIDERS = "+JSON.stringify(selected)},
 {label:"sole244 exact target and source authority",before:"TARGETS = "+py([old]),after:"TARGETS = "+py([target])},
 {label:"prospective historical54 count joins",before:'require(len(recorded) == 53 and len({row["module"] for row in recorded}) == 53,',after:'require(len(recorded) == 54 and len({row["module"] for row in recorded}) == 54,'},
 {label:"prospective selected38 count joins",before:"require(len(SELECTED_PROVIDERS) == 37 and len(set(SELECTED_PROVIDERS)) == 37 and",after:"require(len(SELECTED_PROVIDERS) == 38 and len(set(SELECTED_PROVIDERS)) == 38 and"},
 {label:"prospective carriers38 count joins",before:'require(len(carriers) == 37 and len({row["module"] for row in carriers}) == 37 and',after:'require(len(carriers) == 38 and len({row["module"] for row in carriers}) == 38 and'},
 {label:"prospective restored38 gate",before:'require(len(self.provider_paths) == 37, "Selected accepted providers did not all restore")',after:'require(len(self.provider_paths) == 38, "Selected accepted providers did not all restore")'},
 {label:"prospective final38 gate",before:'len(self.report["restored_accepted_objects"]) == 37)',after:'len(self.report["restored_accepted_objects"]) == 38)'},
 {label:"prospective activation38 count",before:'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 37,',after:'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 38,'},
 {label:"prospective54 custody filename",before:"ACCEPTED_OBJECT_IDENTITIES_53.json",after:"ACCEPTED_OBJECT_IDENTITIES_54.json"},
 {label:"244 result scope",before:'"schema": "p196-four-lower-finite-exit-native242-result-v1"',after:'"schema": "'+S.schema+'"'},
 {label:"244 pass scope",before:'"PASS_FOUR_LOWER_FINITE_EXIT_CORE"',after:'"'+S.pass+'"'},
 {label:"244 activation scope",before:'"ROOT_APPROVED_FOUR_LOWER_FINITE_EXIT_CORE_ACCEPTED_OBJECTS_ONLY"',after:'"'+S.activation_status+'"'}
 ];
 function apply(s,gs){for(const g of gs){g.occurrences=s.split(g.before).length-1;if(g.occurrences!==(g.expected_occurrences||1))throw Error("Span count:"+g.label);s=s.split(g.before).join(g.after);}return s;}
 const runner=apply(B["HOSTED_RUNNER.py"],rg),rp=H.fingerprint(runner),oldRp=H.fingerprint(B["HOSTED_RUNNER.py"]),physicalPin=H.fingerprint(B["ACCEPTED_OBJECT_IDENTITIES_53.json"]);
 const wg=[
 {label:"244 pending workflow description",before:"name: P196 sole lower four finite exit with37 admitted providers",after:"name: P196 disabled base two lower one pending38-provider closure"},
 {label:"244 trigger and packet",before:"research/checkpoints/four-lower-finite-exit-core-hosted242",after:S.root,expected_occurrences:2},
 {label:"244 concurrency scope",before:"p196-four-lower-finite-exit-core-single-root-custody",after:"p196-four-base-two-lower-one-core-single-root-custody"},
 {label:"244 step description",before:"Verify the exact activated runner and the lower four finite exit core",after:"Verify the exact activated runner and the base two lower one core"},
 {label:"244 fresh bootstrap and evidence root",before:"p196-four-lower-finite-exit-core-hosted",after:"p196-four-base-two-lower-one-core-hosted",expected_occurrences:2},
 {label:"244 exact draft runner joins",before:oldRp.sha256,after:rp.sha256,expected_occurrences:2},
 {label:"244 workflow self path",before:".github/workflows/p196-four-lower-finite-exit-core.yml",after:S.workflow},
 {label:"prospective54 custody filename",before:"ACCEPTED_OBJECT_IDENTITIES_53.json",after:"ACCEPTED_OBJECT_IDENTITIES_54.json",expected_occurrences:2},
 {label:"actual54 custody byte/hash placeholders remain None",before:'assert len(custody)=='+physicalPin.bytes+' and hashlib.sha256(custody).hexdigest()=="'+physicalPin.sha256+'"',after:"assert len(custody)==None and hashlib.sha256(custody).hexdigest()==None"},
 {label:"244 artifact scope",before:"p196-four-lower-finite-exit-core-native-",after:"p196-four-base-two-lower-one-core-native-"}
 ];
 const workflow=apply(B["HOSTED_WORKFLOW.yml.txt"],wg);
 function inv(s,gs){for(const g of gs.slice().reverse()){if(s.split(g.after).length-1!==g.occurrences)throw Error("Inverse count:"+g.label);s=s.split(g.after).join(g.before);}return s;}
 if(inv(runner,rg)!==B["HOSTED_RUNNER.py"]||inv(workflow,wg)!==B["HOSTED_WORKFLOW.yml.txt"])throw Error("Whole inverse");
 return {target,selected,runner,workflow,delta:{schema:"p196-native244-pending-executable-delta-v1",status:"DISABLED_ACTUAL242_PROVIDER_PINS_REQUIRED",baseline_head:"a3f8f5f48b821b93f422e0b7fb6698e18e2248e7",baseline_runner:oldRp,baseline_workflow:H.fingerprint(B["HOSTED_WORKFLOW.yml.txt"]),current_runner:rp,current_workflow:H.fingerprint(workflow),runner_groups:rg,workflow_groups:wg,runner_group_count:rg.length,workflow_group_count:wg.length,whole_forward:true,whole_inverse:true,pending_physical_identity_pins_are_null:true,no_final_manifest_claim:true,all_other_engine_and_resource_logic_exact:true,no_native_execution:true}};
};