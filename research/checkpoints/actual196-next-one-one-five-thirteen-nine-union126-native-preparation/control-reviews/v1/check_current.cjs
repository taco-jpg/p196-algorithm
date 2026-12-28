"use strict";
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function pinEq(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
function declarations(s){
 const d=[...s.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 return d.map((m,i)=>{let text=s.slice(m.index,i+1<d.length?d[i+1].index:s.length);
  text=text.split(/^#print axioms/m)[0].split(/^end /m)[0].replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd();
  return {name:m[3],private:!!m[1],kind:m[2],text,index:m.index,line:s.slice(0,m.index).split("\n").length};});
}
function extract(source,audit,module){
 const ds=declarations(source),ps=ds.filter(d=>!d.private),ex=[...audit.matchAll(/^example\b/gm)];
 const r={endpoints:ps.map(d=>module+"."+d.name),full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{},declarations:ds};
 function args(t){let i=0,ns=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]!=="(")break;let st=++i,dep=1,col=-1;
   for(;i<t.length&&dep;i++){if(t[i]==="(")dep++;if(t[i]===")")dep--;if(t[i]===":"&&dep===1&&col<0)col=i;}
   if(dep||col<0)throw Error("Malformed binder");ns.push(...t.slice(st,col).trim().split(/\s+/));}
  if(t[i]!==":")throw Error("Missing result colon");return ns;}
 if(ex.length!==ps.length)throw Error("Imported example count");
 for(let i=0;i<ps.length;i++){const d=ps[i],name=r.endpoints[i],at=d.text.indexOf(d.name)+d.name.length,end=d.text.indexOf(":=",at);
  const es=ex[i].index+ex[i][0].length,ee=audit.indexOf(":=",es),next=i+1<ex.length?ex[i+1].index:audit.length;
  r.raw_public_types[name]=d.text.slice(at,end);r.raw_expanded_types[name]=audit.slice(es,ee);
  r.full_public_types[name]=r.raw_public_types[name].trim();r.full_expanded_types[name]=r.raw_expanded_types[name].trim();
  r.argument_order[name]=args(r.raw_public_types[name]);r.explicit_argument_counts[name]=r.argument_order[name].length;
  const body=audit.slice(ee,next).split(/^#print axioms/m)[0].trim();
  const c=/^:=\s*by\s+exact\s+([A-Za-z0-9_.]+)\s+([\s\S]+)$/.exec(body);
  if(!c)throw Error("Missing exact full imported caller");r.calls[name]={name:c[1],args:c[2].trim().split(/\s+/)};
 }
 return r;
}

function canonical(v){if(Array.isArray(v))return "["+v.map(canonical).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";return JSON.stringify(v);}
function eq(a,b){return canonical(a)===canonical(b);}
function ascii(v){return canonical(v).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function assignment(s,name){const m=new RegExp("^"+name+"\\s*=\\s*","m").exec(s);if(!m)throw Error(name);let st=m.index+m[0].length,d=0,q=false,e=false;for(let i=st;i<s.length;i++){const c=s[i];if(q){if(e)e=false;else if(c==="\\")e=true;else if(c==='"')q=false;continue;}if(c==='"'){q=true;continue;}if(c==="["||c==="{")d++;if(c==="]"||c==="}"){d--;if(d===0)return JSON.parse(s.slice(st,i+1));}if(!d&&c==="\n")return JSON.parse(s.slice(st,i));}throw Error("Unterminated "+name);}
function blocks(s,indent=""){const ms=[...s.matchAll(new RegExp("^"+indent+"(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]","gm"))];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)]));}
function frames(s,fs,inv=false){for(const f of inv?[...fs].reverse():fs){const a=inv?f.after:f.before,b=inv?f.before:f.after;if(s.split(a).length-1!==f.count)throw Error("Multiplicity "+f.id);s=s.split(a).join(b);}return s;}
function run(I,H){ const originalH=H,memo=new Map();H=s=>{if(!memo.has(s))memo.set(s,originalH(s));return memo.get(s);};
 const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass});
 const r=I.current,b=I.baseline,bd=I.bound,M=I.metadata,J=p=>JSON.parse(r[p].content),BJ=p=>JSON.parse(bd[p].content);
 const S=J("scope.json"),C=BJ("CONTROL_REVIEW_CONTRACT.json"),B=BJ("binding/ACTUAL_SOURCE_BINDING.json"),P=I.prefix,core=I.core;
 const ctrl=r["prepare_next_history_gate.py"].content,old=b["prepare_next_history_gate.py"].content,leaves=Object.fromEntries(M.core.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 check("actual source commit parent tree and subtree",B.source_commit===core&&B.source_tree===M[core].tree.sha&&M[core].parents.length===1&&M[core].parents[0].sha===I.data&&M.core.sha===B.source_subtree&&!M.core.truncated);
 check("binding sole parent exact core",M[I.binding].parents.length===1&&M[I.binding].parents[0].sha===core);
 check("exact current fixed scope1/8/3/126",S.targets.length===1&&eq([S.new_module_count,S.new_endpoint_count,S.new_native_stages,S.old_module_count,S.provider_union_count,S.portable_provider_ready_count],[1,8,3,126,126,126]));
 check("unarmed scope has no early authority",S.status!=="FROZEN"&&S.source_commit===null&&S.activation_base===null&&S.root_control_review===null&&S.independent_control_review===null&&!B.current_approval&&!B.activation_ready&&!B.native_acceptance);
 check("accepted providers excluded from current native selection",S.targets[0].module.endsWith(".OneFiveThirteenNineReturnFrontier")&&S.task33_selected_or_imported===false&&S.old_builds===0&&S.old_replays===0&&S.new_tool_builds===0&&eq(S.pending124_dependencies,[])&&eq(S.pending126_dependencies,[]));
 check("current contract schema identity counts",C.schema==="p196-next-one-one-five-thirteen-nine-review-contract-v1"&&C.required_report_schema==="p196-next-one-one-five-thirteen-nine-control-review-v1"&&C.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&C.reviewed_commit===core&&!C.source_identity_binding_pending&&eq([C.new_module_count,C.new_endpoint_count,C.old_module_count,C.new_native_stages],[1,8,126,3]));
 check("exact five freeze fields and two distinct controls",eq(C.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"])&&eq(C.controls_required,["root","independent"])&&C.distinct_reviewer_strings_required);
 const ip=assignment(ctrl,"INPUT_PINS"),target=S.targets[0],eps=assignment(ctrl,"EXPECTED_ENDPOINTS");
 check("controller modules endpoints and target hash",eq(assignment(ctrl,"EXPECTED_MODULES"),[target.module])&&eq(eps,target.endpoints)&&H(ascii(S.targets)).sha256===assignment(ctrl,"TARGET_DESCRIPTOR_SHA")&&assignment(ctrl,"TARGET_DESCRIPTOR_SHA")===C.target_descriptor_sha256);
 check("exact74 current input pins",Object.keys(ip).length===74&&eq(ip,B.input_pins));
 for(const[p,pin]of Object.entries(ip)){const x=r[p],l=leaves[p];check("input "+p,!!x&&pinEq(H(x.content),pin)&&l?.sha===pin.git_blob&&l?.size===pin.bytes&&l?.mode==="100644");}
 const roles=Object.fromEntries(B.actual_runtime_roles.map(x=>[x.role,x]));
 check("exact77 actual role names",Object.keys(C.roles).length===77&&B.actual_runtime_roles.length===77&&eq(Object.keys(C.roles).sort(),Object.keys(roles).sort()));
 for(const[k,pin]of Object.entries(C.roles)){const p=pin.path.slice(P.length+1),l=leaves[p],x=r[p],a=roles[k];check("role "+k,pin.path===P+"/"+p&&!!x&&pinEq(H(x.content),pin)&&l?.sha===pin.git_blob&&l?.size===pin.bytes&&a.path===pin.path&&pinEq(a,pin)&&a.actual_leaf.sha===l.sha);}

 const D=J("PROGRAM_DELTA.json");
 check("exact four current program deltas",D.baseline_commit===I.baseline_commit&&eq(D.pairs.map(x=>x.file),["prepare_next_history_gate.py","git_origin_cache.py","source_review_contract.py","research-serotine95-next-history.yml.txt"]));
 for(const p of D.pairs){check("before and after program pins "+p.file,pinEq(H(b[p.file].content),p.before)&&pinEq(H(r[p.file].content),p.after));check("whole forward frame "+p.file,frames(b[p.file].content,p.frames)===r[p.file].content);check("whole inverse frame "+p.file,frames(r[p.file].content,p.frames,true)===b[p.file].content);}
 check("48 records49 controller occurrences",D.pairs[0].frames.length===48&&D.pairs[0].frames.reduce((n,x)=>n+x.count,0)===49);
 const cb=blocks(ctrl),ob=blocks(old),F=J("FUNCTION_BINDINGS.json");
 check("all28 top-level names",Object.keys(cb).length===28&&eq(Object.keys(cb),Object.keys(ob))&&eq(Object.keys(cb),Object.keys(F.top_level)));
 const changed=[];for(const n of Object.keys(cb)){const same=cb[n]===ob[n];if(!same)changed.push(n);check("complete callable "+n,pinEq(H(cb[n]),F.top_level[n].current)&&pinEq(H(ob[n]),F.top_level[n].baseline)&&same===F.top_level[n].literal);}
 check("only five specified blocks change",eq(changed,["load_scope","bind_control_review","preflight","prepare","NativeGate"]));
 const cm=blocks(cb.NativeGate,"    "),om=blocks(ob.NativeGate,"    ");check("seven native methods",Object.keys(cm).length===7&&eq(Object.keys(cm),Object.keys(om)));
 for(const n of Object.keys(cm))check("complete native method "+n,pinEq(H(cm[n]),F.native_methods[n].current)&&pinEq(H(om[n]),F.native_methods[n].baseline)&&(cm[n]===om[n])===F.native_methods[n].literal);
 check("strict5290 native stage identical",cm.stage===om.stage&&H(cm.stage).bytes===5290&&H(cm.stage).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d");
 const R=J("RESTORATION_DELTA.json"),rs=r["restore_received_task19_task26.py"].content,rb=blocks(rs),db=blocks(R.complete_donor);
 check("complete donor and current installer literal bindings",R.complete_current===rs&&R.complete_donor===r["restore_received_task32.py"].content&&pinEq(H(R.complete_donor),R.donor)&&pinEq(H(rs),R.current)&&R.old_donor_file_modified===false);
 check("nine donor utility names",eq(R.utility_functions_literal,["require","sha","pins","no_duplicates","parse","relative","read_pinned","pair_pin","write_new"]));
 for(const n of R.utility_functions_literal)check("literal installer utility "+n,rb[n]===db[n]);
 check("installer uses supplied data cache and literal validator",!/^import .*subprocess|^from .*subprocess|^import .*urllib|^import .*requests/gm.test(rs)&&rs.includes("validator.validate_original_members(case, members)")&&rs.includes("cache.read(origin, cap)")&&!rs.includes("subprocess.run(")&&!rs.includes("download_workflow"));
 check("installer exact member validation ordering",rs.includes("member_count = 3 + 7 * len(modules)")&&rs.includes("selected_members == 17")&&rs.includes('require(output == descriptor["providers"] and list(output) == list(modules)'));
 check("installer readonly whole-file readback",rs.includes("write_new(path, raw)")&&rs.includes("path.chmod(0o444)")&&rs.includes("pair_pin(pins(path.read_bytes())) == output[module][role]")&&rs.includes("not path.is_symlink()"));
 const plan=J("EXTRA_RECEIVED_TASK19_TASK26_PLAN.json"),g=plan.groups[0],u124=J("PROVIDER_UNION124.json"),u126=J("PROVIDER_UNION126.json"),proj=J("PROJECT_CLOSURE.json"),cs=J(g.case_file),desc=JSON.parse(I.descriptor.content),exc=J("TASK19_TASK26_TRANSPORT_EXCEPTION.json");
 check("literal installer plan schema and status",plan.schema==="p196-next1-received-task19-task26-restoration-plan-v1"&&plan.status==="VERIFIED_RECEIVED_MEMBERS"&&rs.includes('"'+plan.schema+'"')&&rs.includes('"'+plan.status+'"'));
 check("exact124 plus2 boundary124/126/248/4/252",eq([plan.provider_count_before,plan.provider_count_after,plan.extra_provider_count,plan.source_object_files_before,plan.source_object_files_added,plan.source_object_files_after],[124,126,2,248,4,252]));
 check("fixed installer caps",eq(plan.limits,{max_object_bytes:8388608,max_metadata_bytes:1048576,max_total_bytes:16777216})&&assignment(rs,"MAX_OBJECT_BYTES")===plan.limits.max_object_bytes&&assignment(rs,"MAX_METADATA_BYTES")===plan.limits.max_metadata_bytes&&assignment(rs,"MAX_TOTAL_BYTES")===plan.limits.max_total_bytes);
 for(const[n,p]of [["PLAN_PIN","EXTRA_RECEIVED_TASK19_TASK26_PLAN.json"],["BASE_UNION_PIN","PROVIDER_UNION124.json"],["COMPLETE_UNION_PIN","PROVIDER_UNION126.json"],["VALIDATOR_PIN","validate_received_originals.py"]])check("installer constant "+n,pinEq(assignment(rs,n),H(r[p].content)));
 check("all124 prior complete provider rows literal",u124.provider_count===124&&u126.provider_count===126&&u124.source_object_files===248&&u126.source_object_files===252&&eq(u126.providers.slice(0,124),u124.providers));
 const added=u126.providers.slice(124),mods=added.map(x=>x.module);
 check("append only two accepted providers",eq(mods,["P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions","P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier"])&&eq(plan.module_order,mods)&&eq(g.module_order,mods));
 check("exact126 union ordering and uniqueness",u126.providers.length===126&&new Set(u126.order).size===126&&eq(u126.order,u126.providers.map(x=>x.module))&&!u126.order.includes("P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"));
 const seven=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 check("all126 exact seven-field project projections",proj.old_modules.length===126&&eq(proj.old_modules,u126.providers.map(x=>Object.fromEntries(seven.map(k=>[k,x[k]])))));
 check("one target127 project nodes",proj.new_modules.length===1&&proj.old_module_count===126&&proj.new_endpoint_count===8&&proj.new_native_stages===3&&proj.project_order.length===127&&new Set(proj.project_order).size===127);
 const order=new Map(proj.project_order.map((m,i)=>[m,i]));let edges=0;
 for(const row of [...proj.old_modules,...proj.new_modules]){const deps=row.imports.filter(m=>m.startsWith("P196."));edges+=deps.length;check("exact filtered project adjacency "+row.module,eq(proj.project_edges[row.module],deps)&&deps.every(d=>order.has(d)&&order.get(d)<order.get(row.module)));}
 check("exact244 internal edges no extra graph keys",edges===244&&Object.keys(proj.project_edges).length===127);
 for(const n of ["P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.PrefixInverse","P196.Foundations.LychrelDigitSums"])check("external Std excluded "+n,eq(proj.project_edges[n],[]));
 check("executed preflight retains P196 filter and full row equality",cb.preflight.replace(/\s+/g,"").includes('project["old_modules"]==[{k:node[k]forkin("module","imports","source","object","restoration","accepted_key","acceptance_kind")}fornodeinprovider_union["providers"]]')&&cb.preflight.includes('deps=[n for n in node["imports"] if n.startswith("P196.")]')&&cb.preflight.includes('assert project["project_edges"][node["module"]]==deps'));
 check("prepare keeps intermediate123/246 then124/248",cb.prepare.includes('"provider_count":123')&&cb.prepare.includes('"source_object_files":246')&&cb.prepare.includes('"provider_count":124')&&cb.prepare.includes('"source_object_files":248'));
 check("prepare and native consumer exact new result name",cb.prepare.includes('"VERIFIED_RECEIVED_TASK19_TASK26_DATA_ONLY"')&&cm.__init__.includes('"VERIFIED_RECEIVED_TASK19_TASK26_DATA_ONLY"')&&cm.execute.includes("==3")&&cm.execute.includes("==1"));

 check("admitted descriptor whole hash and current authority",pinEq(H(I.descriptor.content),g.descriptor_origin)&&desc.status==="VERIFIED"&&desc.schema==="p196-verified-original-modules-receiving-v2"&&eq(desc.original,g.original)&&eq(desc.original_partition,g.original_partition));
 check("historical124 context and six original admission receipts",desc.historical_context_provider_count===124&&cs.original_old_module_count===124&&g.historical_context_provider_count===124&&Object.keys(desc.expected_old_objects).length===124&&eq(desc.expected_old_objects,cs.expected_old_objects)&&desc.original_stage_receipts===6);
 check("accepted two remain separate from failedTask42",eq(desc.module_order,mods)&&eq(desc.original_partition.accepted,mods)&&eq(desc.original_partition.failed,[target.module]));
 check("same CASE complete bytes and carrier origin",pinEq(H(r[g.case_file].content),g.case_pin)&&pinEq(H(r[g.case_file].content),g.case_origin)&&eq(desc.case_origin,g.case_origin)&&desc.case_origin.commit===g.carrier.commit);
 check("prior1 receiver1 combined2 preserved",desc.prior_archive_tool_requests===1&&desc.receiver_archive_requests===1&&desc.combined_archive_transfers===2&&exc.prior_archive_tool_acquisition.requests===1&&exc.authorized_receiver_transfer.maximum_requests===1&&exc.combined_archive_transfer_limit===2&&eq(desc.transport_exception_origin,plan.transport_exception_origin));
 check("closed original and parser zero installer proof actions",exc.original_terminal_latch==="CLOSED_SPENT1"&&exc.saved_parser_latch==="CLOSED_SPENT1"&&desc.accepted_proof_processes===0&&desc.native_processes===0&&desc.ref_mutations===0&&plan.original_endpoint_requests===0&&plan.accepted_proof_replays===0&&plan.native_processes===0);
 check("actual carrier and receiver identities",eq(desc.carrier,g.carrier)&&eq(desc.receiver,g.receiver_identity)&&M[g.carrier.commit].tree.sha===g.carrier.tree&&M.carrierMembers.sha===M.carrierPathProof.leaf.sha);
 const members=g.carrier.members,ml=Object.fromEntries(M.carrierMembers.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));let total=g.descriptor_origin.bytes,objectCount=0;
 check("exact17 unique portable roles",Object.keys(members).length===17&&Object.keys(ml).length===17&&new Set(Object.values(members).map(x=>x.original_member)).size===17);
 for(const[role,p]of Object.entries(members)){const l=ml[p.original_member],cap=role.endsWith("/object")?plan.limits.max_object_bytes:plan.limits.max_metadata_bytes;total+=p.bytes;if(role.endsWith("/object"))objectCount++;check("portable leaf "+role,p.commit===g.carrier.commit&&p.path===cs.output_prefix+"/members/"+p.original_member&&l?.sha===p.git_blob&&l?.size===p.bytes&&l?.mode==="100644"&&p.bytes>0&&p.bytes<=cap);}
 check("two opaque leaf-only objects bounded total",objectCount===2&&total===plan.measured_selected_and_descriptor_bytes&&total<=plan.limits.max_total_bytes);
 const available=Object.fromEntries(u124.providers.map(x=>[x.module,x]));
 for(const row of added){const p=cs.providers.find(x=>x.module===row.module),d=desc.providers[row.module];check("received row authority "+row.module,row.restoration==="received_task19_task26"&&row.accepted_key===null&&row.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&eq(row.imports,p.imports)&&eq(row.imports,d.imports)&&row.source.received_commit===g.carrier.commit&&row.object.commit===g.carrier.commit);
 for(const role of ["source","object"])check("received pair "+role+" "+row.module,row[role].bytes===d[role].bytes&&row[role].sha256===d[role].sha256&&row[role].bytes===members[row.module+"/"+role].bytes&&row[role].sha256===members[row.module+"/"+role].sha256&&row[role].git_blob===members[row.module+"/"+role].git_blob);
 for(const dep of row.imports){const q=available[dep];check("same actual direct dependency "+row.module+" <- "+dep,!!q&&["source","object"].every(role=>q[role].bytes===p.direct_dependency_pins[dep][role].bytes&&q[role].sha256===p.direct_dependency_pins[dep][role].sha256));}available[row.module]=row;}
 const man=J("GIT_ORIGIN_CACHE_MANIFEST.json"),omf=JSON.parse(b["GIT_ORIGIN_CACHE_MANIFEST.json"].content),cacheLeaves=Object.fromEntries(M.cache.tree.filter(x=>x.type==="blob").map(x=>[x.path,x])),oldMap=new Map(omf.entries.map(e=>[e.original_commit+":"+e.original_path,e]));
 check("actual517 addresses115 origins48 opaque leaves",man.entries.length===517&&Object.keys(man.original_api_commits).length===115&&man.entries.filter(e=>e.content_kind!=="utf8").length===48&&Object.keys(cacheLeaves).length===517);
 const inherited=man.entries.filter(e=>oldMap.has(e.original_commit+":"+e.original_path)),fresh=man.entries.filter(e=>!oldMap.has(e.original_commit+":"+e.original_path));
 check("all496 inherited addresses change only destination prefix",omf.entries.length===496&&inherited.length===496&&inherited.every(e=>{const o=oldMap.get(e.original_commit+":"+e.original_path);return eq({...e,cache_path:o.cache_path},o);}));
 check("exact21 append19 ordinary2 opaque",fresh.length===21&&fresh.filter(e=>e.content_kind==="utf8").length===19&&fresh.filter(e=>e.content_kind!=="utf8").length===2);
 for(const e of man.entries){const rel=e.cache_path.slice((P+"/origin-cache/").length),l=cacheLeaves[rel];check("cache leaf "+e.original_commit+":"+e.original_path,e.cache_path===P+"/origin-cache/"+e.original_commit+"/"+e.original_path&&l?.sha===e.expected.git_blob_sha1&&l?.size===e.expected.bytes&&l?.mode==="100644"&&e.original_leaf.sha===l.sha&&e.original_leaf.size===l.size&&!!man.original_api_commits[e.original_commit]);}
 const cacheBinding=J("ORIGIN_CACHE_BINDING.json");check("actual DATA/cache immutable identity",cacheBinding.snapshot_commit===I.data&&cacheBinding.snapshot_tree===M[I.data].tree.sha&&cacheBinding.snapshot_cache_tree===M.cache.sha&&cacheBinding.cache_prefix===P+"/origin-cache"&&cacheBinding.status==="ACTUAL_DATA_SNAPSHOT_BOUND");

 const inv=J("FULL_TYPE_INVENTORY.json").modules[0],src=r["sources/OneFiveThirteenNineReturnFrontier.lean.txt"].content,aud=r["sources/ImportedAudit1.lean.txt"].content,rev=J("source-reviews/OneFiveThirteenNineReturnFrontier/COMBINED_REVIEW.json"),api=extract(src,aud,target.module);
 check("current e239 source original8a73 audit and9d0 review",H(src).git_blob===target.source_git_blob&&H(src).sha256===target.source_sha256&&H(aud).git_blob===target.audit_git_blob&&H(aud).sha256===target.audit_sha256&&pinEq(H(r["source-reviews/OneFiveThirteenNineReturnFrontier/COMBINED_REVIEW.json"].content),target.original_source_review));
 check("strict genuine schema status and origin strings",rev.schema==="p196-independent-source-api-review-v1"&&rev.status==="SOURCE_API_PASS_NATIVE_PENDING"&&rev.source_origin===target.source_origin_commit&&rev.audit_origin===target.audit_origin_commit&&rev.source.path===target.source_origin_path&&rev.audit.path===target.audit_origin_path&&rev.checks_failed===0&&eq(rev.blockers,[]));
 check("numeric imported8 source-only state",rev.explicit_imported_types===8&&target.explicit_imported_types===8&&rev.native_acceptance===false&&api.endpoints.length===8&&eq(api.endpoints,eps));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("complete type map "+k,eq(api[k],inv[k])&&eq(api[k],rev[k]));
 for(const n of api.endpoints)check("complete imported caller "+n,api.calls[n].name===n&&eq(api.calls[n].args,api.argument_order[n]));
 check("exact Lean imports all accepted before target",eq([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),target.imports)&&eq(target.imports,proj.new_modules[0].imports)&&target.imports.every(m=>u126.order.includes(m)));
 check("eight complete axiom print names preserved",eq([...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),target.source_axiom_commands)&&eq([...aud.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),target.audit_axiom_commands));
 const allow=J("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");check("allowlist adapter controller current schema equality",allow.schema==="p196-next-one-source-review-schema-allowlist-v1"&&r["source_review_contract.py"].content.includes(allow.schema)&&ctrl.includes(allow.schema));
 check("workflow invokes only current packet prefix",r["research-serotine95-next-history.yml.txt"].content.includes(P)&&!r["research-serotine95-next-history.yml.txt"].content.includes("research/checkpoints/actual196-next-three-nongrowing-return-chain-native-preparation/"));
 check("historical unconsumed subset prose grants no execution authority",!ctrl.includes("SELECTED_RETAINED_SUBSET.json")&&!Object.hasOwn(ip,"SELECTED_RETAINED_SUBSET.json")&&!Object.values(C.roles).some(v=>v.path.endsWith("/SELECTED_RETAINED_SUBSET.json")));
 check("current binding records zero prohibited actions",["original_requests","original_parser_invocations","archive_requests","opaque_body_reads","accepted_proof_processes","native_processes","ref_mutations"].every(k=>B[k]===0));

 const OP=I.originProofs;
 for(const[k,p]of [["source",{git_blob:target.source_git_blob,bytes:target.source_bytes}],["genuine",target.original_source_review],["descriptor",g.descriptor_origin],["received_case",g.case_origin]])check("new exact original Git path "+k,OP[k].leaf.type==="blob"&&OP[k].leaf.sha===p.git_blob&&OP[k].leaf.size===p.bytes);
 check("actual author final and current bound lineage",OP.author_final.commit.sha===I.authorFinal&&OP.author_final.leaf.sha==="672d9c3527fc9e961750b60ce2db02f424a6e59a");
 check("no runtime role modified through author final",!I.coreFinalDiff.some(d=>Object.values(C.roles).some(v=>v.path===P+"/"+d.path)));
 check("source audit review cache all unchanged through final",!I.coreFinalDiff.some(d=>d.path.startsWith("sources/")||d.path.startsWith("source-reviews/")||d.path.startsWith("origin-cache/")));
 const prior=JSON.parse(I.baselineControl.content);check("distinct prior control reused without its suite replay",prior.reviewed_commit===I.baseline_commit&&prior.checks_failed===0&&prior.checks_passed>0&&prior.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 const ar=JSON.parse(I.authorReads["author_checks/AUTHOR_REPORT.json"].content);check("current author packet binds exact core and actual binding",ar.source_commit===core&&ar.binding_commit===I.binding&&ar.data_commit===I.data&&ar.native_acceptance===false);
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-task42-only-independent-current-checks-v1",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,counts:{roles:77,input_pins:74,cache:517,providers:126,project_nodes:127,project_edges:244,endpoint_types:8,native_stage_bytes:5290}};
}
module.exports={run,extract,assignment,blocks,canonical};
