function buildObservationContinuationController(input,H){
 const {basis,mixed,helper,catalog,policy,policy_pin,source_peer,source_peer_API,source_peer_INDEX,namespace,claim_marker,admission_schema}=input;
 const clone=x=>JSON.parse(JSON.stringify(x));
 const block=(t,n)=>{const lines=t.split("\n"),start=lines.findIndex(s=>new RegExp("^def "+n+"\\(").test(s));if(start<0)throw Error(n);let end=start+1;while(end<lines.length&&(!/^\S/.test(lines[end])||/^#/.test(lines[end])))end++;return lines.slice(start,end).join("\n")+"\n";};
 const jconst=(t,n)=>{const p=t.indexOf(n+" = json.loads(");if(p<0)throw Error(n);let z=t.slice(p+(n+" = json.loads(").length);if(z.startsWith("r'''"))return JSON.parse(z.slice(4,z.indexOf("'''",4)));const l=z.split("\n")[0];return JSON.parse(JSON.parse(l.slice(0,l.lastIndexOf(")"))));};
 const assignment=(t,n)=>{const start=t.indexOf(n+" = json.loads(");if(start<0)throw Error(n);const sub=t.slice(start),tail=sub.startsWith(n+" = json.loads(r'''")?sub.indexOf("''')")+4:sub.indexOf("\n");return sub.slice(0,tail);};
 const jsonAssign=(n,v)=>n+" = json.loads("+JSON.stringify(JSON.stringify(v))+")";
 let current=basis;const spans=[];
 function replace(label,before,after){if(before===after)return;if(current.split(before).length!==2)throw Error(label+": replacement count");current=current.replace(before,after);spans.push({label,before,after});}
 replace("accurate module docstring",current.slice(current.indexOf('"""'),current.indexOf('"""',current.indexOf('"""')+3)+3),'"""One fresh Observation Part01 repair and two unchanged original zero-entry first continuations.\nNine accepted copies, three process gates and exact full imported type drivers are retained.\nRoot alone freezes, activates and creates the current bindings; original global files stay immutable.\n"""');
 for(const line of basis.split("\n").filter(l=>l.includes("original196-prebadge-observation-prefix-three-current9-artifact-only"))){
  replace("live namespace "+line.slice(0,35),line,line.replaceAll("original196-prebadge-observation-prefix-three-current9-artifact-only",namespace));
 }
 replace("claim marker", 'CLAIM_MARKER = "ORIGINAL196_PREBADGE_OBSERVATION_PREFIX_THREE_CURRENT9_HOSTED_RESERVED"','CLAIM_MARKER = '+JSON.stringify(claim_marker));
 replace("new live owner only", "OWNER_ANCHOR = 8297535583", "OWNER_ANCHOR = 8302706624");
 const sources=catalog.sources.map(r=>r.source_identity.git_blob);
 replace("selected source tuple",current.split("\n").find(l=>l.startsWith("TARGET_SOURCES = ")), "TARGET_SOURCES = ("+sources.map(x=>JSON.stringify(x)).join(", ")+",)");
 const ex=current.split("\n").find(l=>l.startsWith("EXCLUDED_PRIOR_SOURCES = "));
 const oldFailed=policy.source_contracts[0].ancestor_repair.old_rejected_source.git_blob;
 if(ex.includes(oldFailed))throw Error("unexpected old exclusion");replace("exclude consumed original Part01",ex,ex.slice(0,-1).replace(/,\s*$/, "")+", "+JSON.stringify(oldFailed)+",)");
 for(const which of ["BEGIN","END"]){const line=current.split("\n").find(l=>l.startsWith("ROOT_ADMISSION_"+which+" = "));
 replace("dedicated eight-field delimiter "+which,line,'ROOT_ADMISSION_'+which+' = '+JSON.stringify("<!-- "+(which==="END"?"/":"")+admission_schema+" -->"));}
 const specs=jconst(basis,"TARGET_SPECS");
 catalog.sources.forEach((r,i)=>{Object.assign(specs[i],{source:r.source_identity,imports:r.imports,predecessor:r.predecessor,entry_kind:r.entry_kind});});
 replace("exact current source specifications",assignment(current,"TARGET_SPECS"),jsonAssign("TARGET_SPECS",specs));
 const sourceReview={status:"CLOSED_DISTINCT_ENVIRONMENT_REPAIR_AND_RETAINED_ROOT_STRUCTURAL_REVIEW",reviewer:"EnvironmentRecovery",peer:source_peer,complete_repair_peer_API:source_peer_API,repair_peer_INDEX:source_peer_INDEX,selected_source_ids:sources,retained_whole_source_review:catalog.sources[0].source_review.retained_whole_source_review};
 const globals=[
 'CONTINUATION_ENTRY_PREFIX = '+JSON.stringify(policy.continuation_entry_prefix),
 'CONTINUATION_PREFIX = CONTINUATION_ENTRY_PREFIX',
 'CONTINUED_SOURCES = frozenset('+JSON.stringify(sources.slice(1))+')',
 'ZERO_ENTRY_AUTHORITIES = {}',
 jsonAssign("ZERO_ENTRY_POLICY_PIN",policy_pin),jsonAssign("ZERO_ENTRY_POLICY",policy),
 jsonAssign("OBSERVATION_REPAIR_PEER_PIN",source_peer),jsonAssign("OBSERVATION_SOURCE_REVIEW",sourceReview)
 ].join("\n")+"\n\n";
 replace("complete exact two-held policy globals","def ident(data):",globals+"def ident(data):");
 let added=helper;
 for(const n of ["current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process"])added+=block(mixed,n);
 replace("original-evidence helper and literal process guards","def validate_legacy_copy_catalog():",added+"def validate_legacy_copy_catalog():");
 for(const n of ["configure_deadline","root_binding_expected","read_root_binding","reserve_original","check_target"]){
  replace("literal accepted mixed-control function "+n,block(current,n),block(mixed,n));
 }
 let rfc=block(mixed,"root_file_creation_authority").replaceAll("FFBA_ROOT_H10_PART02_REPAIR_PART03_CURRENT14_ADMISSIONS_V1",admission_schema);
 replace("eight-field current admission with exact target cardinality",block(current,"root_file_creation_authority"),rfc);
 let pf=block(current,"preflight");
 pf=pf.replace('"THREE_FRESH_OBSERVATION_STRUCTURAL_PREFIXES_EXACT_CURRENT9_NO_REPLAY"','"ONE_FRESH_REPAIRED_PART01_TWO_ORIGINAL_HELD_PREFIXES_CURRENT9"');
 const srStart=pf.indexOf('    source_review = M["review_evidence"]["source_review"]'),srEnd=pf.indexOf('    checked(Path(__file__)');
 pf=pf.slice(0,srStart)+'    if M["review_evidence"]["source_review"] != OBSERVATION_SOURCE_REVIEW:\n        raise RuntimeError("Exact distinct repaired-source peer and retained whole-source review differ")\n'+pf.slice(srEnd);
 pf=pf.replace('or target["full_topological_sequence"] != index):','or target["full_topological_sequence"] != index\n                or target["entry_kind"] != specification["entry_kind"]\n                or target["native_entries_at_preparation"] != 0):');
 const anchor='    if not all(os.environ.get(k) for k in ("ACTIONS_RUNTIME_TOKEN", "ACTIONS_RESULTS_URL", "FFBA_NODE_BINARY")):';
 pf=pf.replace(anchor,'    validate_zero_entry_evidence()\n    for target in TARGETS:\n        if target["source"]["git_blob"] in CONTINUED_SOURCES:\n            read_original_zero_entry_authority(target)\n    assert_continuation_paths_absent()\n'+anchor);
 replace("current source-loop and continuation preflight",block(current,"preflight"),pf);
 const api=block(current,"api"),needle='        or path == "/issues/comments/" + str(OWNER_ANCHOR)';
 const exact=sources.slice(1).map(s=>'        or path == "/contents/" + CONTINUATION_ENTRY_PREFIX + "/'+s+'.json?ref=main"').join("\n")+"\n";
 replace("only the two fixed continuation contents GET paths",api,api.replace(needle,exact+needle));
 let main=block(current,"main").replace("EXACT_THIRTEEN_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION","EXACT_NINE_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION").replace("ORIGINAL_THREE_FRESH_OBSERVATION_STRUCTURAL_PREFIX_CHECK","ORIGINAL_ONE_FRESH_TWO_FIRST_CONTINUATIONS_OBSERVATION_CHECK");
 replace("accurate current stage labels",block(current,"main"),main);
 let reverse=current;for(const s of spans.slice().reverse()){if(reverse.split(s.after).length!==2)throw Error("inverse "+s.label);reverse=reverse.replace(s.after,s.before);}if(reverse!==basis)throw Error("inverse differs");
 const names=[...current.matchAll(/^def (\w+)\(/gm)].map(m=>m[1]),oldNames=[...basis.matchAll(/^def (\w+)\(/gm)].map(m=>m[1]);
 const functions=names.map(name=>({name,status:!oldNames.includes(name)?"ADDED":block(current,name)===block(basis,name)?"LITERAL":"ADAPTED",current:H(block(current,name)),prior:oldNames.includes(name)?H(block(basis,name)):null}));
 return {current,sourceReview,specs,delta:{schema:"ENV_OBSERVATION_CURRENT9_REPAIR_TWO_HELD_EXACT_DELTA_V1",basis:H(basis),current:H(current),spans,forward_inverse_exact:true,functions},summary:{spans:spans.length,functions:Object.fromEntries(["LITERAL","ADAPTED","ADDED"].map(s=>[s,functions.filter(f=>f.status===s).length]))}};
}
