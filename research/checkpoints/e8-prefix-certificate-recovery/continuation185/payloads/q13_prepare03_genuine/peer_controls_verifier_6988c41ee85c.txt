(function Q13Prep03IndependentControls(I,B,H,G){
 const rows=[],ck=(label,c)=>rows.push({label,pass:c===true}),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
 const T=Object.fromEntries(Object.entries(I.roles).map(([k,p])=>[k,B[p.git_blob]])),J=k=>JSON.parse(T[k]),a=J("API"),iv=J("inverse"),mi=J("metadata_inverse"),old=T.baseline_driver,cur=T.driver;
 function applyLiteral(base,groups,reverse){
  let s=base;for(const g of reverse?[...groups].reverse():groups){const from=reverse?g.after:g.before,to=reverse?g.before:g.after,offs=reverse?g.after_offsets:g.before_offsets;
   ck("literal occurrence count "+reverse+" "+g.label,offs.length===g.count);
   for(const p of [...offs].sort((a,b)=>b-a)){ck("exact literal slice "+reverse+" "+g.label+" "+p,s.slice(p,p+from.length)===from);s=s.slice(0,p)+to+s.slice(p+from.length);}
  }return s;
 }
 for(const role of ["driver","workflow"]){
  const r=iv[role];ck("inverse before identity "+role,eq(G.textPin(T["baseline_"+role]),r.before));ck("inverse after identity "+role,eq(G.textPin(T[role]),r.after));
  ck("complete literal forward "+role,applyLiteral(T["baseline_"+role],r.groups,false)===T[role]);
  ck("complete literal reverse "+role,applyLiteral(T[role],r.groups,true)===T["baseline_"+role]);
 }
 function applyJSON(text,r,back){
  let v=JSON.parse(text);
  for(const g of r.groups){let p=v;for(const k of g.path.slice(0,-1))p=p[k];const key=g.path.at(-1),oldPresent=back?g.after_present:g.before_present,newPresent=back?g.before_present:g.after_present,ov=back?g.after:g.before,nv=back?g.before:g.after;
   ck("JSON precondition "+r.role+" "+back+" "+JSON.stringify(g.path),Object.hasOwn(p,key)===oldPresent&&(!oldPresent||eq(p[key],ov)));
   if(newPresent)p[key]=clone(nv);else delete p[key];
  }
  const orders=new Map(r.object_order.map(x=>[JSON.stringify(x.path),back?x.before_keys:x.after_keys]));
  function sort(v,path){if(Array.isArray(v))return v.map((x,i)=>sort(x,[...path,i]));if(!v||typeof v!=="object")return v;const keys=orders.get(JSON.stringify(path))||Object.keys(v);if(orders.has(JSON.stringify(path)))ck("JSON explicit complete key set "+r.role+" "+back+" "+JSON.stringify(path),eq([...keys].sort(),Object.keys(v).sort()));return Object.fromEntries(keys.map(k=>[k,sort(v[k],[...path,k])]));}
  return json(sort(v,[]));
 }
 for(const r of [...iv.JSON,...mi.entries]){
  ck("JSON before complete pin "+r.role,eq(G.textPin(T["baseline_"+r.role]),r.before));ck("JSON after complete pin "+r.role,eq(G.textPin(T[r.role]),r.after));
  ck("complete JSON forward "+r.role,applyJSON(T["baseline_"+r.role],r,false)===T[r.role]);
  ck("complete JSON reverse "+r.role,applyJSON(T[r.role],r,true)===T["baseline_"+r.role]);
 }
 const starts=s=>[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(m=>({name:m[1],start:m.index}));
 const bs=starts(old),cs=starts(cur);ck("42 complete top-level functions",bs.length===42&&cs.length===42&&a.functions.length===42);
 for(let i=0;i<a.functions.length;i++){
  const f=a.functions[i];ck("function order "+f.name,bs[i].name===f.name&&cs[i].name===f.name);
  for(const [side,s,ss]of[["before",old,bs],["after",cur,cs]]){const d=f[side],end=ss[i+1]?.start??s.indexOf('if __name__ == "__main__":',d.start);
   ck("independent complete function span "+side+" "+f.name,d.start===ss[i].start&&d.end===end&&s.slice(d.start,d.end)===d.text);
   ck("whole function pin "+side+" "+f.name,eq(G.textPin(d.text),d.pin));
   ck("contained exact function header "+side+" "+f.name,d.text.startsWith(d.header+"\n")&&eq(G.textPin(d.header),d.header_pin));
  }
  ck("unchanged header "+f.name,f.before.header===f.after.header&&f.header===f.after.header&&f.header_unchanged===true);
  ck("complete body change classification "+f.name,f.whole_body_unchanged===(f.before.text===f.after.text));
 }
 const changed=a.functions.filter(f=>f.before.text!==f.after.text).map(x=>x.name);
 ck("only two reviewed functions changed",eq(changed,["common","validate_primitive_plan"])&&a.unchanged_complete_body_count===40);
 const common=a.functions.find(x=>x.name==="common");ck("common only checkout namespace",common.before.text.split("e8-thirteen-late-carry-sixth62502-checkout").join("e8-thirteen-late-carry-sixth62503-checkout")===common.after.text);
 const guard=a.functions.find(x=>x.name==="validate_primitive_plan");ck("guard only exact reviewed source-schema replacement",guard.before.text.split(T.baseline_guard).join(T.current_guard)===guard.after.text&&guard.before.text.split(T.baseline_guard).length===2);
 ck("scoped_endpoints complete successful implementation preserved",a.functions.find(x=>x.name==="scoped_endpoints").before.text===a.functions.find(x=>x.name==="scoped_endpoints").after.text);
 ck("seven nested declarations",a.nested_functions.length===7);
 for(const f of a.nested_functions){
  for(const[side,s]of[["before",old],["after",cur]]){const d=f[side];ck("nested complete range "+side+" "+f.name,s.slice(d.start,d.end)===d.text&&eq(G.textPin(d.text),d.pin));ck("nested contained exact header "+side+" "+f.name,d.text.startsWith(d.header+"\n"));
   ck("nested header serialization "+side+" "+f.name,eq(G.textPin(d.header+(side==="before"?"\n":"")),d.header_pin));
  }
  ck("nested unchanged header and whole body "+f.name,f.before.header===f.after.header&&f.before.text===f.after.text&&f.header_unchanged&&f.whole_body_unchanged);
 }
 function pyJSON(raw){return JSON.parse(raw.replace(/"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|\b(?:True|False|None)\b/g,m=>m[0]==='"'||m[0]==="'"?m:({True:"true",False:"false",None:"null"})[m]));}
 const gv={};for(const f of a.globals){
  for(const[side,s]of[["before",old],["after",cur]]){const d=f[side];ck("complete global range "+side+" "+f.name,s.slice(d.start,d.end)===d.prefix+d.raw);ck("parsed Python global value "+side+" "+f.name,d.unparsed===true?f.name==="PLAN_KEYS"&&eq(JSON.parse("["+d.raw.slice(1,-1)+"]").sort(),Object.keys(J("outer")).sort()):eq(pyJSON(d.raw),d.value));}
  ck("global classification "+f.name,f.raw_unchanged===(f.before.raw===f.after.raw));gv[f.name]=f.after.value;
 }
 ck("ten unchanged helper files",a.unchanged_helper_sources.length===10);
 for(const h of a.unchanged_helper_sources){ck("helper complete source identity "+h.role,eq(G.textPin(h.text),h.pin)&&h.text===B[h.pin.git_blob]&&h.body_unchanged);
  for(const d of h.top_level_definitions){ck("helper complete declaration span "+h.role+" "+d.name,h.text.slice(d.start,d.end)===d.text&&eq(G.textPin(d.text),d.pin));ck("helper exact header "+h.role+" "+d.name,d.text.startsWith(d.header+"\n")&&eq(G.textPin(d.header),d.header_pin));}
 }
 const o=J("outer"),pl=J("proof_plan"),bp=J("baseline_proof_plan"),st=gv.STAGING,rt=J("runtime"),c=J("contract");
 for(const[key,gkey]of[["repository","REPO"],["branch","BRANCH"],["workflow_path","WORKFLOW"],["helpers","HELPERS"],["artifacts","ARTIFACTS"],["source","SOURCE_BINDING"],["original_intake","ORIGINAL_INTAKE"],["accepted_input","ACCEPTED"],["staging","STAGING"],["limits","LIMITS"]])ck("outer exact driver constant "+key,eq(o[key],gv[gkey]));
 ck("outer current complete driver identity",o.runner.sha256===G.textPin(cur).sha256&&o.runner.bytes===G.textPin(cur).bytes&&o.runner.path===gv.C11+"/hosted_primitive_two_prepare.py");
 ck("workflow exact outer digest guard",T.workflow.includes("FOUNDATION_PLAN_SHA256: '"+G.textPin(T.outer).sha256+"'"));
 ck("workflow preserves archive/compiler outcome gates",T.workflow.includes("original_accepted_proofs_retried=False")&&T.workflow.includes("new_targets_uncompiled=True")&&T.workflow.includes("new_acceptance_claimed=False"));
 const selectorBlock=T.workflow.split("sparse-checkout: |\n")[1].split(/^\s{6}- /m)[0],selectors=selectorBlock.split("\n").filter(x=>/^            \//.test(x)).map(x=>x.trim().slice(1));
 ck("all exact135 workflow selectors",eq(selectors,rt.selectors.map(x=>x.startsWith("/")?x.slice(1):x))&&selectors.length===135);
 ck("135 selector paths equal runtime inventory",eq(selectors,rt.paths.map(x=>x.path)));
 ck("resource ceilings unchanged",eq(gv.LIMITS,{address_space_bytes:8589934592,cpu_affinity_count:1,cpu_seconds:1200,wall_seconds:1260})&&eq(c.limits,gv.LIMITS)&&eq(o.limits,gv.LIMITS)&&eq(pl.limits,bp.limits));
 for(const name of ["resource_limits","remaining","command","restore","original_recovered","freeze","checked_staging","prepare","install_input_controls"])ck("critical complete executed algorithm retained "+name,a.functions.find(x=>x.name===name).whole_body_unchanged===true);
 ck("all three current nine-installation dictionaries equal",eq(gv.SOURCE_CONTROL_BINDINGS,st.source_control_bindings)&&eq(gv.SOURCE_CONTROL_BINDINGS,pl.thirteen_late_carry_sixth625_staging.source_control_installations)&&eq(gv.SOURCE_CONTROL_BINDINGS,rt.source_control_bindings));
 for(const x of gv.SOURCE_CONTROL_BINDINGS){const r=rt.paths.find(r=>r.path===x.control_path);ck("physical fixed helper tuple "+x.role,!!r&&r.sha256===x.sha256&&r.bytes===x.bytes&&!r.opaque);ck("logical installed path constrained "+x.role,x.path.startsWith(gv.CI));}
 const family=["279f66538bac846a5d49278ae81989fc8f0a1c80","39b5d8e10f8d772e7acc0b05b42ee113174d4fd7","c45838dcea434ff52728e78acfd5a5039999550d","c6b42d5dfd25c7e5918db7cbe5920ff422b264eb"];
 for(const hash of family)ck("exact accepted Sixth625 helper family "+hash,a.unchanged_helper_sources.some(x=>x.pin.git_blob===hash));
 const checked=a.functions.find(x=>x.name==="checked_staging").after.text;
 ck("strict source-write ledger and prefix guards retained",checked.includes('need(record["writes"] == expected_writes')&&checked.includes('item["path"].startswith((CI, SOURCE_PREFIX + "/", EVIDENCE_PREFIX + "/"))'));
 const writes=[...gv.SOURCE_CONTROL_BINDINGS,...gv.TARGET_ORDER.map(n=>gv.TARGET_BINDINGS[n]),{path:gv.NEW_PLAN,sha256:st.proof_plan.sha256,bytes:st.proof_plan.bytes},...st.evidence_copies,...st.actual_metadata].map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes,replaced_original_sha256:null}));
 ck("exact 28 unique fresh writes",writes.length===28&&new Set(writes.map(x=>x.path)).size===28&&st.fresh_write_count===28);
 for(const w of writes)ck("every expected write satisfies unchanged prefix "+w.path,[gv.CI,gv.SOURCE_PREFIX+"/",gv.EVIDENCE_PREFIX+"/"].some(p=>w.path.startsWith(p)));
 ck("source prefix selects exactly one fixed source",eq(writes.filter(x=>x.path.startsWith(gv.SOURCE_PREFIX+"/")).map(x=>x.path),gv.TARGET_ORDER.map(n=>gv.TARGET_BINDINGS[n].path)));
 ck("new plan uses only current target module and record",eq(pl.target_order,gv.TARGET_ORDER)&&eq(pl.modules,gv.TARGET_BINDINGS)&&gv.TARGET_ORDER.length===1);
 ck("unchanged 465 evidence prefix",eq(bp.evidence.slice(0,465),pl.evidence.slice(0,465))&&pl.evidence.length===465+st.evidence_copies.length+st.actual_metadata.length);
 ck("unchanged 21 support prefix",eq(bp.support_files.slice(0,21),pl.support_files.slice(0,21))&&pl.support_files.length===30);
 ck("exact appended support identities and order",eq(pl.support_files.slice(21),gv.SOURCE_CONTROL_BINDINGS.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}))));
 ck("exact appended evidence identities and order",eq(pl.evidence.slice(465),[...st.evidence_copies,...st.actual_metadata].map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}))));
 ck("sixteen complete bundle entries",gv.BUNDLE_BINDINGS.length===16&&J("static").bundle_file_count===16&&eq(gv.BUNDLE_BINDINGS,J("static").bundle_files));
 ck("no new actual freeze or native claim",Object.entries(a.future_actuals).every(([k,x])=>k==="new_kernel_credit"?x===0:x===null)&&c.source_compiled===false&&c.native_result===null);
 return{schema:"p196.q13.prepare03.independent-controls.v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,checks:rows,write_scope:{prefixes:[gv.CI,gv.SOURCE_PREFIX+"/",gv.EVIDENCE_PREFIX+"/"],writes,q14_prefix_defect_does_not_transfer:true},qualification:{historical_seven_nested_header_pins_include_LF:true,current_nested_headers_omit_LF:true,complete_bodies_unchanged:true,source_mathematics_reused:true,python_execution:0,runtime_execution:0}};
})
