"use strict";
function reviewNext3(I,H){
 const out=[],C=(name,pass)=>out.push({name,pass:!!pass});
 const canonical=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const same=(a,b)=>canonical(a)===canonical(b),J=n=>JSON.parse(I.files[n].content),B=n=>JSON.parse(I.baseline[n].content),F=n=>I.files[n].content;
 const pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const leafMap=a=>Object.fromEntries(a.map(x=>[x.path,x])),leaf=leafMap(I.core_leaves),oldleaf=leafMap(I.baseline_leaves);
 const M=J("CORE_MANIFEST.json"),D=J("PROGRAM_DELTA.json"),MD=J("CONTROL_DELTA.json"),FN=J("FUNCTION_BINDINGS.json"),S=J("scope.json"),P=J("PROJECT_CLOSURE.json"),T=J("FULL_TYPE_INVENTORY.json"),A=J("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),G=J("GIT_ORIGIN_CACHE_MANIFEST.json"),OG=B("GIT_ORIGIN_CACHE_MANIFEST.json"),OB=J("ORIGIN_CACHE_BINDING.json"),U=JSON.parse(I.union.content),K=JSON.parse(I.contract.content),AB=JSON.parse(I.binding.content),PR=JSON.parse(I.peer_control.content);
 C("actual-source-core",I.core_commit.sha===I.source_core&&I.core_commit.tree.sha===AB.source_tree&&AB.source_commit===I.source_core);
 C("actual-binding-parent",I.binding_commit.parents.length===1&&I.binding_commit.parents[0].sha===I.source_core);
 C("baseline-61ca",I.baseline_commit.sha===M.baseline_source&&M.baseline_source==="61ca8711436764f3a547111ef92cff96b2f1cb18");
 C("core-manifest-105",Object.keys(M.files).length===105);
 for(const [n,p]of Object.entries(M.files)){const l=leaf[n];C("actual-core-leaf:"+n,l&&l.type==="blob"&&l.size===p.bytes&&l.sha===p.git_blob);}
 for(const[n,r]of Object.entries(I.files)){const h=H(r.content);C("complete-current-body:"+n,h.git_blob===r.sha&&(!M.files[n]||pinEq(h,M.files[n])));}
 for(const[n,r]of Object.entries(I.baseline)){C("complete-baseline-body:"+n,H(r.content).git_blob===r.sha&&oldleaf[n]&&r.sha===oldleaf[n].sha);}
 C("bound-contract-source",K.reviewed_commit===I.source_core&&K.actual_installer_core===I.source_core);
 C("72-current-role-bindings",Object.keys(K.roles).length===72&&Object.keys(AB.roles).length===72);
 const changedRoles=[];
 for(const[role,r]of Object.entries(K.roles)){const n=r.path.slice(I.prefix.length+1),l=leaf[n],b=AB.roles[role];C("role-actual:"+role,l&&l.sha===r.git_blob&&l.size===r.bytes&&b.commit===I.source_core&&b.path===r.path&&pinEq(r,b));if(oldleaf[n]?.sha!==l?.sha)changedRoles.push(n);else C("role-baseline-preserved:"+role,oldleaf[n].size===l.size);}
 C("changed-role-set-exact",same(changedRoles.sort(),["prepare_next_history_gate.py","research-serotine95-next-history.yml.txt","PROJECT_CLOSURE.json","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","source_review_contract.py","FULL_TYPE_INVENTORY.json"].sort()));
 C("contract-literals-preserved",same(K.required_literals,B("CONTROL_REVIEW_CONTRACT.json").required_literals));
 C("selected124-union-body",H(I.union.content).git_blob===leaf["PROVIDER_UNION124.json"].sha&&U.provider_count===124&&U.ready_provider_count===124);
 C("scope-counts",S.targets.length===3&&S.new_module_count===3&&S.new_endpoint_count===14&&S.new_native_stages===9&&S.old_module_count===124&&S.provider_union_count===124);
 C("task33-excluded",S.task33_selected_or_imported===false&&S.selected_retained_provider_subset===124&&S.prospective_selected_provider_count===127&&S.provider_append_required===false);
 C("scope-unfrozen",S.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&K.freeze_fields.every(k=>k==="status"||S[k]===null));
 C("no-old-native-or-ledger",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>S[k]===0)&&S.canonical_verifier_invoked===false);
 C("frozen-five-field-contract",same(K.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 C("all-recovery-ready",Object.entries(S).filter(([k])=>k.endsWith("_binding_pending")).every(([,v])=>v===false)&&same(S.pending124_dependencies,[]));
 function replaceAllExact(s,a,b,n,label){C(label+":occurrences",s.split(a).length-1===n);return s.split(a).join(b);}
 for(const d of D.programs){let x=I.baseline[d.file].content;C("program-before:"+d.file,pinEq(H(x),d.before));for(const f of d.frames)x=replaceAllExact(x,f.before,f.after,f.count,"forward:"+d.file+":"+f.id);C("program-forward-complete:"+d.file,x===F(d.file)&&pinEq(H(x),d.after));for(const f of [...d.frames].reverse())x=replaceAllExact(x,f.after,f.before,f.count,"inverse:"+d.file+":"+f.id);C("program-inverse-complete:"+d.file,x===I.baseline[d.file].content);}
 function at(o,path){for(const k of path)o=o[k];return o;}
 function frame(o,f,dir,label){let a=dir?"before":"after",b=dir?"after":"before",par=at(o,f.path.slice(0,-1)),k=f.path.at(-1),exists=Object.prototype.hasOwnProperty.call(par,k);C(label+":before-presence",exists===f[a+"_exists"]);if(exists)C(label+":before-value",same(par[k],f[a]));if(f[b+"_exists"])par[k]=JSON.parse(JSON.stringify(f[b]));else delete par[k];}
 function reorder(o,row,dir){const keys=row[dir?"after":"before"],v=at(o,row.path),n=Object.fromEntries(keys.map(k=>[k,v[k]]));if(!row.path.length)return n;const p=at(o,row.path.slice(0,-1));p[row.path.at(-1)]=n;return o;}
 for(const d of MD.metadata_pairs){const base=I.baseline[d.file].content,current=F(d.file);C("metadata-before-pin:"+d.file,pinEq(H(base),d.before));C("metadata-after-pin:"+d.file,pinEq(H(current),d.after));let x=JSON.parse(base);for(const f of d.frames)frame(x,f,true,"metadata-forward:"+d.file+":"+f.path.join("."));for(const row of d.object_key_orders)x=reorder(x,row,true);C("metadata-forward-raw:"+d.file,JSON.stringify(x,null,2)+"\n"===current);for(const f of [...d.frames].reverse())frame(x,f,false,"metadata-inverse:"+d.file+":"+f.path.join("."));for(const row of d.object_key_orders)x=reorder(x,row,false);C("metadata-inverse-raw:"+d.file,JSON.stringify(x,null,2)+"\n"===base);}
 function blocks(s,methods=false){const rx=methods?/^    def ([A-Za-z_][A-Za-z0-9_]*)/gm:/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)/gm,ms=[...s.matchAll(rx)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)]));}
 const cur=blocks(F("prepare_next_history_gate.py")),prev=blocks(I.baseline["prepare_next_history_gate.py"].content),cm=blocks(cur.NativeGate,true),bm=blocks(prev.NativeGate,true);
 C("all28-top-level-covered",same(Object.keys(cur),FN.top_level_callables.map(f=>f.name))&&same(Object.keys(cur),Object.keys(prev)));
 C("all7-native-methods-covered",same(Object.keys(cm),FN.native_methods.map(f=>f.name))&&same(Object.keys(cm),Object.keys(bm)));
 for(const [rows,now,old]of[[FN.top_level_callables,cur,prev],[FN.native_methods,cm,bm]])for(const r of rows){C("body-pins:"+r.name,pinEq(H(now[r.name]),r.after)&&pinEq(H(old[r.name]),r.before));C("literal-classification:"+r.name,(now[r.name]===old[r.name])===r.literal);}
 C("prepare-literal",cur.prepare===prev.prepare&&pinEq(H(cur.prepare),FN.prepare));C("native-stage-literal",cm.stage===bm.stage&&H(cm.stage).bytes===5290&&pinEq(H(cm.stage),FN.native_stage));
 C("strict-contract-method-literal",cm.require_integrity===bm.require_integrity&&cm.direct_dependencies===bm.direct_dependencies&&cm.__init__===bm.__init__);
 const ip=D.programs[0].frames.find(f=>f.id==="constant.INPUT_PINS"),oldpins=JSON.parse(ip.before.slice(ip.before.indexOf("=")+1)),newpins=JSON.parse(ip.after.slice(ip.after.indexOf("=")+1));C("69-input-pins-covered",Object.keys(newpins).length===69&&Object.keys(AB.inputs).length===69);
 C("exact-seven-input-pin-changes",Object.keys(newpins).filter(k=>!same(newpins[k],oldpins[k])).length===7);
 for(const [n,p]of Object.entries(newpins))C("input-pin-current:"+n,same(p,M.files[n])&&leaf[n].sha===p.git_blob);
 const projkeys=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 C("127-project-nodes",P.project_order.length===127&&Object.keys(P.project_edges).length===127&&P.old_modules.length===124&&P.new_modules.length===3);
 for(let i=0;i<124;i++){const p=U.providers[i],v=Object.fromEntries(projkeys.map(k=>[k,p[k]]));C("old-seven-field-projection:"+p.module,same(P.old_modules[i],v));}
 const all=[...P.old_modules,...P.new_modules],positions=new Map(P.project_order.map((m,i)=>[m,i]));let edgeCount=0;
 for(const r of all){const expected=r.imports.filter(n=>n.startsWith("P196."));edgeCount+=expected.length;C("filtered-edges:"+r.module,same(P.project_edges[r.module],expected));C("topological:"+r.module,expected.every(dep=>positions.has(dep)&&positions.get(dep)<positions.get(r.module)));}
 C("244-edges",edgeCount===244);C("no-unselected-project-dependency",same(P.unselected_dependencies,[])&&P.native_reexecution_of_old===0);
 for(let i=0;i<3;i++){const t=S.targets[i],s=F(t.source_path.slice(I.prefix.length+1)),a=F(t.audit_path.slice(I.prefix.length+1)),r=J(t.original_source_review.local_file),inv=T.modules[i],pub=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],ex=[...a.matchAll(/^example\b/gm)];
  C(t.module+":public-names",same(pub.map(m=>t.module+"."+m[1]),t.endpoints));C(t.module+":audit-count",ex.length===t.endpoints.length&&r.explicit_imported_types===ex.length&&t.explicit_imported_types===ex.length);
  C(t.module+":exact-genuine-status",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.native_acceptance===false&&same(r.blockers,[]));
  C(t.module+":schema-snapshot",A.per_module[t.module]===r.schema&&A.reviewed_snapshot_commit_per_module[t.module]===t.review_snapshot_commit&&r.reviewed_commit===t.source_origin_commit&&r.reviewed_commit===t.review_snapshot_commit);
  C(t.module+":exact-imports",same(s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim()),t.imports)&&same(P.new_modules[i],{module:t.module,imports:t.imports,endpoints:t.endpoints}));
  for(const[role,text]of[["source",s],["audit",a]]){const h=H(text);C(t.module+":"+role+"-pin",h.bytes===t[role+"_bytes"]&&h.sha256===t[role+"_sha256"]&&h.git_blob===t[role+"_git_blob"]);const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];const vals=aliases.filter(k=>k in r).map(k=>r[k]);if("commit"in r[role])vals.push(r[role].commit);C(t.module+":"+role+"-all-origin-aliases",vals.length&&vals.every(v=>typeof v==="string"&&v===t[role+"_origin_commit"]));const blobs=["git_blob","git_blob_sha1"].filter(k=>k in r[role]).map(k=>r[role][k]);C(t.module+":"+role+"-genuine-entry",r[role].path===t[role+"_origin_path"]&&r[role].bytes===h.bytes&&r[role].sha256===h.sha256&&blobs.length&&blobs.every(v=>v===h.git_blob));}
  C(t.module+":genuine-whole-pin",pinEq(H(F(t.original_source_review.local_file)),t.original_source_review));
  const maps={raw_public_types:{},raw_expanded_types:{},full_public_types:{},full_expanded_types:{}};
  for(let j=0;j<pub.length;j++){const e=t.endpoints[j],p=pub[j],q=ex[j],raw=s.slice(p.index+p[0].length,s.indexOf(":=",p.index+p[0].length)),ra=a.slice(q.index+q[0].length,a.indexOf(":=",q.index+q[0].length));maps.raw_public_types[e]=raw;maps.raw_expanded_types[e]=ra;maps.full_public_types[e]=raw.trim();maps.full_expanded_types[e]=ra.trim();C(e+":full-type-equal",raw.trim()===ra.trim());C(e+":caller-order-count",same(t.argument_order[e],inv.argument_order[e])&&same(t.argument_order[e],typeof r.argument_order[e]==="string"?r.argument_order[e].split(/\s+/):r.argument_order[e])&&t.explicit_argument_counts[e]===t.argument_order[e].length&&r.explicit_argument_counts[e]===t.explicit_argument_counts[e]);}
  for(const key of Object.keys(maps)){C(t.module+":"+key+"-genuine",same(maps[key],r[key]));C(t.module+":"+key+"-inventory",same(maps[key],inv[key]));}
 }
 const key=e=>e.original_commit+":"+e.original_path,olds=new Map(OG.entries.map(e=>[key(e),e])),caches=leafMap(I.actual_cache_tree.tree.filter(e=>e.type==="blob"));const added=[];
 C("cache-counts",G.entries.length===490&&OG.entries.length===481&&Object.keys(caches).length===490&&I.actual_cache_tree.truncated===false&&I.actual_cache_tree.sha===OB.snapshot_cache_tree);
 C("cache-prefix-coupled",G.cache_prefix===I.prefix+"/origin-cache"&&OB.cache_prefix===G.cache_prefix&&F("git_origin_cache.py").includes('CACHE_PREFIX = "'+G.cache_prefix+'"'));
 for(const e of G.entries){const rel=e.cache_path.slice(G.cache_prefix.length+1),l=caches[rel];C("cache-actual-leaf:"+key(e),l&&l.sha===e.expected.git_blob_sha1&&l.size===e.expected.bytes&&l.mode===e.expected.mode&&l.type===e.expected.type);const old=olds.get(key(e));if(old){const expected=JSON.parse(JSON.stringify(old));expected.cache_path=expected.cache_path.replace(I.baseline_prefix,I.prefix);C("cache-old-literal:"+key(e),same(e,expected));}else added.push(e);}
 C("exact-nine-new-ordinary",added.length===9&&added.every(e=>e.content_kind==="utf8")&&new Set(added.map(e=>e.original_commit)).size===8);
 C("46-opaque-preserved",G.entries.filter(e=>e.content_kind!=="utf8").length===46&&OG.entries.filter(e=>e.content_kind!=="utf8").length===46);
 for(const e of added){const ac=I.new_origin_commits[e.original_commit],ap=I.new_origin_leaves.find(p=>p.commit===e.original_commit&&p.path===e.original_path);C("new-original-authority:"+key(e),ac.sha===e.original_commit&&ac.tree.sha===e.original_root_tree&&ap.leaf.sha===e.expected.git_blob_sha1&&ap.leaf.size===e.expected.bytes);}
 C("manifest-actual-data-pin",pinEq(H(F("GIT_ORIGIN_CACHE_MANIFEST.json")),OB.manifest_origin)&&OB.snapshot_commit===OB.snapshot_actual_metadata.sha&&OB.snapshot_tree===OB.snapshot_actual_metadata.tree.sha);
 C("peer-current-distinct",PR.schema===K.required_report_schema&&PR.status===K.required_status&&PR.reviewed_commit===I.source_core&&PR.checks_failed===0&&PR.checks_passed>0&&PR.reviewer!=="Root95-current-next3-control");
 for(const[k,v]of Object.entries(K.required_literals))C("peer-literal:"+k,same(PR[k],v));
 for(const[role,v]of Object.entries(K.roles))C("peer-role:"+role,PR[role]&&PR[role].path===v.path&&pinEq(PR[role],v));
 const failed=out.filter(x=>!x.pass);return{schema:"p196-root95-current-next3-control-checks-v1",checks_passed:out.length-failed.length,checks_failed:failed.length,checks:out,qualifications:["Current source/control checks only.","No mathematical proof or accepted native stage was rerun.","Opaque cache objects were authenticated through existing Git leaf metadata without reading their bodies.","The required restoration flags follow exact accepted baseline preservation and the separately sealed current independent control."]};
}

function reviewParser(I,H){
 const rows=[],C=(name,pass)=>rows.push({name,pass:!!pass}),canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),eq=(a,b)=>canon(a)===canon(b),pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const P=I.parser,F=n=>P.files[n].content,J=n=>JSON.parse(F(n)),K=J("PARSER_CONTRACT.json"),D=J("PARSER_ADAPTATION.json"),S=J("STATIC_INPUTS.json"),base=P.baseline.content,BS=JSON.parse(P.baseline_static.content),current=F("native_transcript_parser.cjs"),leaves=Object.fromEntries(P.leaves.map(x=>[x.path,x]));
 for(const[n,r]of Object.entries(P.files)){const h=H(r.content);C("whole-parser-file:"+n,h.git_blob===r.sha&&leaves[n].sha===h.git_blob&&leaves[n].size===h.bytes);}
 C("whole-baseline-parser",pinEq(H(base),D.baseline.parser)&&H(base).git_blob===P.baseline.sha);
 C("whole-baseline-static",pinEq(H(P.baseline_static.content),D.baseline.static)&&H(P.baseline_static.content).git_blob===P.baseline_static.sha);
 C("literal-generic25151",current.slice(0,25151)===base.slice(0,25151)&&pinEq(H(current.slice(0,25151)),K.baseline_parser));
 C("ten-wrapper-frames",D.parser_frames.length===10);
 let x=base;for(const f of D.parser_frames){C("wrapper-forward-occurrences:"+f.id,x.split(f.before).length-1===f.count);x=x.split(f.before).join(f.after);}
 C("complete-parser-forward",x===current&&pinEq(H(current),K.parser_pin));
 for(const f of [...D.parser_frames].reverse()){C("wrapper-inverse-occurrences:"+f.id,x.split(f.after).length-1===f.count);x=x.split(f.after).join(f.before);}
 C("complete-parser-inverse",x===base);
 C("static-whole-pin",pinEq(H(F("STATIC_INPUTS.json")),K.static_packet_pin));
 C("current-source-exact",S.source_core===I.source_core&&K.current_native_source===I.source_core&&S.source_prefix===I.prefix);
 C("current-controller-pin",pinEq(S.controller_pin,H(I.files["prepare_next_history_gate.py"].content)));
 C("entire-current-scope",eq(S.scope_template,JSON.parse(I.files["scope.json"].content)));
 C("all14-current-type-inventory",eq(S.fullTypes,JSON.parse(I.files["FULL_TYPE_INVENTORY.json"].content))&&S.fullTypes.new_endpoint_count===14);
 C("fixed3-14-9-124-127",eq(S.fixed_counts,{modules:3,endpoints:14,native_stages:9,retained_providers:124,prospective_modules:127})&&eq(S.fixed_counts,K.fixed_counts));
 C("literal-stage-pin",eq(S.native_stage_pin,JSON.parse(I.files["FUNCTION_BINDINGS.json"].content).native_stage)&&S.native_stage_pin.bytes===5290);
 C("official-checker-pin-preserved",S.expectedCheckerSha256===BS.expectedCheckerSha256);
 C("old124-object-map-literal",eq(S.expectedOldObjects,BS.expectedOldObjects)&&Object.keys(S.expectedOldObjects).length===124);
 const u=JSON.parse(I.union.content);for(const p of u.providers)C("old-object:"+p.module,eq(S.expectedOldObjects[p.module],{bytes:p.object.bytes,sha256:p.object.sha256}));
 C("literal-provider-union-pin",eq(S.provider_union_pin,BS.provider_union_pin)&&pinEq(S.provider_union_pin,H(I.union.content)));
 const changed=D.static_fields.map(f=>f.field);C("all-static-changes-declared",eq(Object.keys(S).filter(k=>!eq(S[k],BS[k])).sort(),changed.slice().sort()));
 for(const f of D.static_fields)C("static-field:"+f.field,eq(BS[f.field],f.before)&&eq(S[f.field],f.after));
 C("only-five-freeze-fields",eq(S.freeze_fields,JSON.parse(I.contract.content).freeze_fields));
 const wf=I.files["research-serotine95-next-history.yml.txt"].content;for(const[role,name]of Object.entries(S.expected_step_names))C("workflow-step:"+role,wf.includes("- name: "+name));
 C("workflow-name",wf.includes("name: "+S.expected_workflow_name));
 const template=J("ACTUAL_INPUT_TEMPLATE.json");C("actual-input-unfilled",template.log===null&&template.scope===null&&[template.identity,template.originalMetadata,template.terminalPin,template.terminalOrigin,template.terminalCommit].every(function empty(v){return v===null||(v&&typeof v==="object"&&Object.values(v).every(empty));}));
 C("future-intake-remains-unused",K.current_actual_original_invocations===0&&K.original_endpoint_requests===0&&K.artifact_requests===0&&K.native_processes===0);
 C("prior-original-closed",K.prior_original_closed.run_id===52270398887&&K.prior_original_closed.job_id===161645683161&&K.prior_original_closed.log_closed===1&&K.prior_original_closed.parser_closed===1);
 C("pure-parser-boundary",!/\b(?:fetch|XMLHttpRequest|execFile|spawn)\s*\(/.test(current)&&!/\brequire\s*\(/.test(current));
 C("invalid-input-zero-authority",current.includes("const verifiedNames = valid ? base.verified_accepted_modules : [];")&&current.includes("const accepted = valid ? base.accepted.filter"));
 C("partial-prefix-retained",current.includes("partial_acceptance_verified:valid && accepted.length > 0 && !full")&&current.includes("partition:valid ? base.partition : null"));
 C("native-success-all3",current.includes("(base.verified_accepted_modules.length === 3 && base.native_stage_count === 9)"));
 C("no-provider-custody-claim",current.includes("retained_provider_count:124, provider_retention_performed:false")&&current.includes('original196_status:"UNRESOLVED; this parser does not prove or disprove P196."'));
 C("cli-fresh-output-only",F("run_parser.mjs").includes('flag:"wx"')&&F("run_parser.mjs").includes("verifyNextThreeNativeTranscript(input")&&F("run_parser.mjs").includes('new TextDecoder("utf-8",{fatal:true})'));
 const failed=rows.filter(r=>!r.pass);return{schema:"p196-root95-next3-parser-focused-source-checks-v1",checks_passed:rows.length-failed.length,checks_failed:failed.length,checks:rows,parser_invocations:0,synthetic_replays:0,original_requests:0,qualification:"Focused current source, complete wrapper inverse, literal verifier, complete static scope/types and original-custody contract review only. No parser fixture or actual original was executed."};
}
module.exports={reviewNext3,reviewParser};

