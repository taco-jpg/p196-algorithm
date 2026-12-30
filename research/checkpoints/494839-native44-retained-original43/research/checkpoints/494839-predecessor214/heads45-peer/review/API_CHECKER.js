function apiAudit(p,H,extract) {
 const out=[],failed=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 function add(kind,id,checks,detail){const r={kind,id,checks};if(detail!==undefined)r.detail=detail;out.push(r);for(const[k,v]of Object.entries(checks))if(v!==true)failed.push({kind,id,check:k,detail})}
 const sources=new Map(p.sources.map(x=>[x.pin.git_blob,x]));
 const bytes=new Map(p.sources.map(x=>[x.pin.git_blob,H.utf8(x.text)]));
 function decl(r,kind){const s=sources.get(r.source.git_blob),span=r.span??r,full=H.utf8(r.full),sb=bytes.get(r.source.git_blob)??[];
 add(kind,r.qualified_name??r.namespace+"."+r.name,{
 source_present:!!s,source_pin:!!s&&pinEq(s.pin,r.source),
 full_interval:span.end_byte-span.start_byte===full.length&&full.every((v,i)=>v===sb[span.start_byte+i]),
 full_reconstruction:r.type+r.separator+r.body===r.full,
 full_pin:pinEq(H.pin(r.full),r.full_pin),type_pin:pinEq(H.pin(r.type),r.type_pin),body_pin:pinEq(H.pin(r.body),r.body_pin),
 declared_name:new RegExp("^(?:private\\s+)?"+r.kind+"\\s+"+r.name+"(?:\\s|:|\\()").test(r.full)
 },{source:r.source.git_blob,start_byte:span.start_byte,end_byte:span.end_byte})}
 for(const s of p.sources)add("whole_source",s.pin.git_blob,{identity:pinEq(H.pin(s.text),s.pin)});
 for(const r of p.api.own)decl(r,"own_api");for(const r of p.api.called)decl(r,"called_api");
 for(const f of p.index.files){const s=sources.get(f.git_blob),api=p.api.own.filter(x=>x.source.git_blob===f.git_blob);
 const imports=[...s.text.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
 const prints=[...s.text.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1].includes(".")?x[1]:p.index.namespace+"."+x[1]);
 add("source_index",f.path,{
 pin:pinEq(s.pin,f),imports:eq(imports,f.imports),prints:eq(prints,f.prints),
 declaration_order:eq(api.map(x=>x.name),f.declarations.map(x=>x.name)),
 declaration_spans:api.every((x,i)=>eq(x.span,f.declarations[i].span)),
 namespace:s.text.includes("namespace "+p.index.namespace+"\n"),
 autoImplicit:s.text.includes("set_option autoImplicit false"),
 source_only:!/\b(sorry|axiom|native_decide|run_tac)\b/.test(s.text),
 no_reserved_at:!/\bdef at\b|\babbrev at\b/.test(s.text)})}
 const ns="W20ScalarT240.Terminal22Selected16Forced24HeadsPhase45";
 const root=[...extract(p.partition,"P196.W20ScalarT240.Terminal22Selected16Forced24HeadsPhase45Partition",ns,H),...extract(p.reduced,"P196.W20ScalarT240.Terminal22Selected16Forced24HeadsPhase45Reduced",ns,H)];
 const old=extract(p.oldReduced,"P196.W20ScalarT240.Terminal22Selected16Forced24HeadsPhase45Reduced",ns,H);
 const current=root.filter(x=>x.source.git_blob===p.reduced.pin.git_blob);
 for(const r of root)decl(r,"root_api");
 for(let j=0;j<current.length;j++)add("repair_declaration",current[j].name,{name:current[j].name===old[j].name,type:current[j].type===old[j].type,body:current[j].body===old[j].body,full:current[j].full===old[j].full});
 add("namespace_repair","whole",{
 forward:p.oldReduced.text.replace("open ExceptionalPrefix\n","open ExceptionalPrefix JointChargeSupport\n")===p.reduced.text,
 backward:p.reduced.text.replace("open ExceptionalPrefix JointChargeSupport\n","open ExceptionalPrefix\n")===p.oldReduced.text,
 byte_delta:p.reduced.pin.bytes-p.oldReduced.pin.bytes===19,
 exact_highCarry:p.api.called.some(x=>x.qualified_name==="W20ScalarT240.JointChargeSupport.highCarry")});
 for(const r of p.unionRecords)decl(r,"reused_union_api");
 const common=["(hc : capsB width rows=true)","(b : Nat)","(hb : b=0 ∨ b=80 ∨ b=160)","(hw15 : 15≤width)","(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])","(h36 : (rows.getD (b+36) []).getD 4 0=13)"];
 for(const r of current)add("same_actual",r.name,{same_premises:common.every(x=>r.type.includes(x)),no_new_existential:!r.type.includes("∃"),same_arguments:r.body.includes("width rows hc b hb hw15 h27 h36")});
 return {records:out,failed,root};
}