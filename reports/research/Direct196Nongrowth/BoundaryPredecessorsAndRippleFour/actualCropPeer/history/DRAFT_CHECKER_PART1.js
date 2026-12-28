
function reviewCropTerminal(I) {
  const C=[], checks=(id,pass,evidence)=>{const x={id,pass:!!pass,evidence};C.push(x);if(!pass){const e=new Error("Independent crop review failure: "+id);e.partial={checks:C,failed:x};throw e;}};
  const norm=s=>s.replace(/\s+/g," ").trim();
  const B=I.bodies, P=I.pins, N=I.names;
  for(const [k,raw]of Object.entries(B))checks("pin."+k,JSON.stringify(H.textPin(raw))===JSON.stringify(P[k]),P[k]);
  const fixed={core_source:"ef14078ce70b75dd8157e812454bca8a3f1cf0bb",core_audit:"cbea37655a4ec823c29e6a0314981fc90d1ea106",actual_safety_source:"285348775243e29dfc6c5328d5bb19f6c81252f0",actual_safety_audit:"72c442fe1c0c70f7e78c6fcdd6df51fafa94f6df",actual_ng_source:"590a4706c6d27c995526c2d2c77638004f2f9786",actual_ng_audit:"29cfcca7275b78c89d10d7f7f9a22b8733a2f305",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"};
  for(const[k,v]of Object.entries(fixed))checks("selected."+k,P[k].git_blob===v,v);
  const sig={};for(const sp of I.publicSpecifications){sig[sp.key]=U.signature(B[sp.key],sp.name);const g=sig[sp.key];checks("public."+sp.name+".arity",g.names.length===sp.arity,g.names);checks("public."+sp.name+".names",JSON.stringify(g.names)===JSON.stringify(sp.args),g.names);if(sp.fullType)checks("public."+sp.name+".type",norm(g.source_type)===norm(sp.fullType),g.source_type);if(sp.domain)checks("public."+sp.name+".domain",norm(g.binderText)===norm(sp.domain),g.binderText);}
  const parentSig=U.signature(B.actual_parent,N.parent);
  checks("actual.domain_parent_safety",norm(parentSig.binderText)===norm(sig.actual_safety_source.binderText),parentSig.binderText);
  checks("actual.domain_safety_ng",norm(sig.actual_safety_source.binderText)===norm(sig.actual_ng_source.binderText),sig.actual_ng_source.binderText);
  checks("core.single_public",JSON.stringify([...B.core_source.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]))===JSON.stringify([N.core]),N.core);
  checks("core.only_import",JSON.stringify([...B.core_source.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Direct196Nongrowth.TenNinePairInterruption"]),"Exact existing donor import.");
  for(const key of ["core_source","actual_safety_source","actual_ng_source"]){const s=B[key].replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");checks("source.no_placeholder."+key,!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(s),"No new proof placeholder/native tactic.");}
  const se=JSON.parse(B.safety_edits),ne=JSON.parse(B.ng_edits);
  for(const [label,ed,oldS,newS,oldA,newA]of [["safety",se,B.actual_parent,B.actual_safety_source,B.actual_parent_audit,B.actual_safety_audit],["ng",ne,B.actual_safety_source,B.actual_ng_source,B.actual_safety_audit,B.actual_ng_audit]]){
    checks("inverse."+label+".old_end_unique",U.count(oldS,ed.oldEnd)===1,ed.oldEnd);
    checks("inverse."+label+".forward",ed.headerInsert+oldS.replace(ed.oldEnd,ed.newEnd)===newS,"Whole parent source retained.");
    checks("inverse."+label+".backward",newS.slice(ed.headerInsert.length).replace(ed.newEnd,ed.oldEnd)===oldS,"Exact inverse.");
    checks("inverse."+label+".audit_prefix",oldA+ed.auditSuffix===newA,"Every previous audit byte retained.");
    checks("inverse."+label+".new_example_count",[...ed.auditSuffix.matchAll(/^example\b/gm)].length===1,"One additive example.");
  }
  const correction=JSON.parse(B.safety_correction);
  checks("history.core_repair_forward",B.core_r0.replace(correction.from,correction.to)===B.core_source,correction.to);
  checks("history.core_repair_inverse",B.core_source.replace(correction.to,correction.from)===B.core_r0,correction.from);
  checks("history.core_repair_unique",U.count(B.core_r0,correction.from)===1&&U.count(B.core_source,correction.to)===1,"One explicit16-to10 weakening.");
  checks("history.core_type_unchanged",U.signature(B.core_r0,N.core).source_type===sig.core_source.source_type,"Full21 unchanged.");
  const sm=JSON.parse(B.safety_metadata),nm=JSON.parse(B.ng_metadata);
  checks("reuse.setup_literal",B.core_source.includes(sm.reuse.setup)&&B.interruption.includes(sm.reuse.setup),"Six helper steps remain literal.");
  for(const [name,txt]of sm.reuse.blocks)checks("reuse.common."+name,B.core_source.includes(txt)&&B.interruption.includes(txt),H.textPin(txt));
  checks("reuse.actual_guard_literal",B.actual_safety_source.includes(sm.reuse.actualGuardTransport)&&B.guard_donor.includes(sm.reuse.actualGuardTransport),"Closed272 guard transport retained bytewise.");
  const outputPeer=JSON.parse(B.output_peer),late=JSON.parse(B.output_late_binding);
  checks("reuse.output_current_source",outputPeer.adapter.git_blob===P.output_adapter.git_blob&&late.selected.adapter.git_blob===P.output_adapter.git_blob,P.output_adapter);
  checks("reuse.output_core",outputPeer.core.git_blob===P.output_core.git_blob&&late.selected.core.git_blob===P.output_core.git_blob,P.output_core);
  checks("reuse.output_consumer_binding",late.consumer.source===P.actual_ng_source.git_blob&&late.consumer.audit===P.actual_ng_audit.git_blob,late.consumer);
  checks("reuse.output_public_literal",U.decl(B.output_adapter,"corrected_residual_output_transport")===U.decl(B.output_adapter_old,"corrected_residual_output_transport"),"The full7 public proof/type remains exact.");
  checks("reuse.minimal_source",JSON.parse(B.minimal_peer).source.git_blob===P.minimal_core.git_blob,P.minimal_core);
  checks("reuse.old_counts_not_replayed",I.reuse.minimal169.replayed===false&&I.reuse.output365.replayed===false&&I.reuse.interruption272.replayed===false,"No old suite is executed.");

  const close={")":"(","]":"[","}":"{","⟩":"⟨"};
  function outer(s){s=s.trim();while(s[0]==="("){let depth=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")"&&--depth===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
  function splitTop(s,token){s=outer(s);const st=[];for(let i=0;i<s.length;i++){const c=s[i];if(!st.length&&s.slice(i,i+token.length)===token)return [s.slice(0,i).trim(),s.slice(i+token.length).trim()];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(st.pop()!==close[c])throw Error("Logical delimiter mismatch");}}throw Error("Top-level token absent: "+token+" in "+s.slice(0,100));}
  function eqProp(a,b){return norm(outer(a))===norm(outer(b));}
  function exists(s){s=outer(s);if(!s.startsWith("∃ "))throw Error("Expected existential");return splitTop(s,",");}
  function globalFrame(rt){const [existing,e]=splitTop(rt,"∧"),[binder,body]=exists(e),[history,branch]=splitTop(body,"∧");const premises=[];let rest=branch;for(let i=0;i<6;i++){const pair=splitTop(rest,"→");premises.push(pair[0]);rest=pair[1];}return {existing,binder,history,premises,branch:outer(rest)};}
  const frames={parent:globalFrame(parentSig.returnType),safety:globalFrame(sig.actual_safety_source.returnType),ng:globalFrame(sig.actual_ng_source.returnType)};
  const additions={};
  for(const [label,old,newer]of [["safety",frames.parent,frames.safety],["ng",frames.safety,frames.ng]]){
    for(const f of ["existing","binder","history"])checks("retention."+label+"."+f,eqProp(old[f],newer[f]),newer[f]);
    checks("retention."+label+".six_guards",old.premises.every((x,i)=>eqProp(x,newer.premises[i])),newer.premises);
    const [left,right]=splitTop(newer.branch,"∧");
    checks("retention."+label+".whole_old_branch",eqProp(left,old.branch),{oldHash:H.textPin(outer(old.branch)),newLeftHash:H.textPin(outer(left))});
    const oldLast=splitTop(old.branch,"∧")[1];
    const [oldNine,oldExists]=splitTop(oldLast,"→"),[newNine,newExists]=splitTop(right,"→");
    checks("retention."+label+".same_nine",eqProp(oldNine,newNine),newNine);
    const [oldBind,oldPayload]=exists(oldExists),[newBind,newPayload]=exists(newExists);
    checks("retention."+label+".same_a_N_j",eqProp(oldBind,newBind),newBind);
    const [kept,added]=splitTop(newPayload,"∧");
    checks("retention."+label+".whole_witness_payload",eqProp(kept,oldPayload),{oldHash:H.textPin(outer(oldPayload)),newLeftHash:H.textPin(outer(kept))});
    additions[label]=outer(added);
  }
  const addedSafe="6 ≤ j → j % 2 = 0 → ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual (columnSum a N) (columnSum p L) N j r ∧ (columnSum p L r = 8 → backCarry (columnSum p L) (N + 1) (r + 1) = 0)";
  const addedNG="6 ≤ j → j % 2 = 0 → ∃ r, (P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual (columnSum a N) (columnSum p L) N j r ∧ (columnSum p L r = 8 → backCarry (columnSum p L) (N + 1) (r + 1) = 0)) ∧ CroppedNongrowingOutput (columnSum a N) (columnSum p L) N r";
  checks("addition.safety_exact",eqProp(additions.safety,addedSafe),additions.safety);
  checks("addition.nongrowing_exact",eqProp(additions.ng,addedNG),additions.ng);

  let auditOperands=0;
  for(const sp of I.publicSpecifications){
    const text=sp.key==="core_source"?B.core_audit:sp.key==="actual_safety_source"?se.auditSuffix:ne.auditSuffix;
    const m=/^example\b/m.exec(text);checks("audit."+sp.name+".example",!!m,"Exact additive audit example.");
    const t=text.slice(m.index).replace(/^example\b/,"theorem __audit"),g=U.signature(t,"__audit");
    checks("audit."+sp.name+".full_type",norm(g.source_type)===norm(sig[sp.key].source_type),H.textPin(g.source_type));
    checks("audit."+sp.name+".args",JSON.stringify(g.names)===JSON.stringify(sp.args),g.names);
    const body=t.slice(g.end).match(/^:=\s*by\s*([\s\S]*?)(?=\n#print axioms)/);
    checks("audit."+sp.name+".application",!!body&&norm(body[1])==="exact "+sp.fqn+" "+sp.args.join(" "),body?norm(body[1]):null);
    for(let i=0;i<sp.args.length;i++)checks("audit."+sp.name+".operand."+i,g.names[i]===sp.args[i],sp.args[i]);
    auditOperands+=sp.args.length;
    checks("audit."+sp.name+".axioms",text.includes("#print axioms "+sp.fqn),sp.fqn);
    checks("source."+sp.name+".axioms",B[sp.key].includes("#print axioms "+sp.name),sp.name);
  }
