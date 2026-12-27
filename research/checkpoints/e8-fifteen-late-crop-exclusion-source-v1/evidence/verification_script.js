(function verifyFifteenLateUnit(payloads,P,G){
const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ok=(id,condition,evidence)=>{checks.push({id,status:condition?"PASS":"FAIL",evidence});if(!condition)throw Error(id);};
const bodies=new Map(Object.values(payloads).map(o=>[o.pin.git_blob,o]));
for(const [role,o]of Object.entries(payloads))ok("full-body:"+role,eq(G.textPin(o.text),o.pin),o.pin);
function span(role,d,s){
 ok("header-span:"+role+":"+d.name,s.slice(d.start_utf16,d.type_end_utf16)===d.header,d.header_pin);
 ok("definition-span:"+role+":"+d.name,s.slice(d.start_utf16,d.end_utf16)===d.definition,d.definition_pin);
 ok("header-pin:"+role+":"+d.name,eq(G.textPin(d.header),d.header_pin),d.header_pin);
 ok("definition-pin:"+role+":"+d.name,eq(G.textPin(d.definition),d.definition_pin),d.definition_pin);
}
const apis={};
for(const [role,ar]of [["source","api"],["composition","composition_api"]]){
 const o=payloads[role],a=JSON.parse(payloads[ar].text),ds=P.declarations(o.text);apis[role]=a;
 ok("api-source:"+role,eq(o.pin,a.source),a.source);
 ok("all-declarations:"+role,eq(ds,a.declarations),ds.length);
 ok("declaration-count:"+role,ds.length===a.declaration_count,ds.length);
 const options=[...o.text.matchAll(/^set_option .+$/gm)].map(x=>x[0]);
 ok("actual-options:"+role,eq(options,a.options)&&eq(options,["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]),options);
 ok("actual-imports:"+role,eq([...o.text.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),a.imports),a.imports);
 ok("one-namespace:"+role,eq([...o.text.matchAll(/^namespace\s+(\S+)/gm)].map(x=>x[1]),[a.namespace])&&eq([...o.text.matchAll(/^end\s+(\S+)/gm)].map(x=>x[1]),[a.namespace]),a.namespace);
 const pub=ds.filter(d=>d.kind==="theorem"&&!d.private),prints=[...o.text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>a.namespace+"."+x[1]);
 ok("public-types:"+role,eq(pub,a.public_types)&&pub.length===a.public_endpoint_count,pub.map(d=>d.name));
 ok("public-print-order:"+role,eq(prints,a.printed_endpoints)&&eq(prints,pub.map(d=>a.namespace+"."+d.name)),prints);
 ok("prints-before-namespace-close:"+role,o.text.lastIndexOf("#print axioms ")<o.text.lastIndexOf("end "+a.namespace),true);
 for(const [label,txt]of [["raw",o.text],["masked",P.mask(o.text)]])ok("forbidden-token-"+label+":"+role,!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(txt),label);
 for(const d of ds)span(role,d,o.text);
 for(const d of a.complete_supplier_declarations){
  const s=bodies.get(d.source.git_blob);ok("supplier-body:"+role+":"+d.qualified_name,!!s&&eq(s.pin,d.source),d.source);span(role+":supplier",d,s.text);
 }
 for(const x of a.private_aliases){
  ok("alias-source:"+role+":"+x.alias,o.text.slice(x.start_utf16,x.end_utf16)===x.text,x.text_pin);
  ok("alias-pin:"+role+":"+x.alias,eq(G.textPin(x.text),x.text_pin),x.text_pin);
  ok("alias-private:"+role+":"+x.alias,x.supplier.private&&x.text.includes("\x60"+x.supplier_module)&&x.text.includes("\x60"+x.supplier.qualified_name),x.supplier.source);
 }
}
ok("new-source-counts",apis.source.declaration_count===15&&apis.source.public_endpoint_count===2&&apis.source.private_aliases.length===6&&apis.composition.declaration_count===1&&apis.composition.public_endpoint_count===1,{declarations:16,public:3,own_private_aliases:6});
for(const x of apis.source.inherited_aliases){
 const def=bodies.get(x.defining_source.git_blob),sup=bodies.get(x.supplier.source.git_blob);
 ok("inherited-macro:"+x.name,!!def&&def.text.includes('macro "'+x.name+'"')&&!payloads.source.text.includes('macro "'+x.name+'"'),x.defining_source);
 span("inherited-supplier",x.supplier,sup.text);
}
const d=JSON.parse(payloads.dependencies.text),pd=JSON.parse(payloads.prior_dependencies.text),j=JSON.parse(payloads.joint_dependencies.text),pj=JSON.parse(payloads.prior_joint_dependencies.text);
ok("standalone-counts",d.original_count===100&&d.accepted_dependency_count===101&&d.pending_provider_count===2&&d.new_target_count===1&&d.logical_count===104,{original:100,accepted:101,pending:2,new:1,total:104});
for(const m of d.original622_order)ok("original100:"+m,eq(d.original622_records[m],pd.original622_records[m]),d.original622_records[m]);
ok("accepted-Crop-record",eq(d.accepted_crop,pd.accepted_crop),d.accepted_crop);
ok("joint-counts",j.original622_count===102&&j.separately_accepted_logical_prerequisite_count===7&&j.pending_provider_count===17&&j.new_target_count===2&&j.logical_module_count===128,{original:102,separate_accepted:7,pending:17,new:2,total:128});
for(const m of j.original622_order)ok("original102:"+m,eq(j.original622_records[m],pj.original622_records[m]),j.original622_records[m]);
const seen=new Set();for(const m of j.logical_order){
 ok("unique-logical:"+m,!seen.has(m),m);
 for(const i of j.logical_modules[m].imports??[])if(i.startsWith("P196."))ok("topological:"+m+"->"+i,seen.has(i),{module:m,import:i});
 seen.add(m);
}
for(const p of j.pending_suppliers){
 const o=bodies.get(p.source.git_blob);
 ok("pending-full-source:"+p.module,!!o&&eq(o.pin,p.source),p.source);
 ok("pending-imports:"+p.module,eq([...o.text.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),j.logical_modules[p.module].imports),p.module);
}
ok("no-runtime-map",d.runtime_input_map===null&&j.runtime_input_map===null&&j.compile_plan===null&&j.accepted_object_union_created===false,{runtime_input:null,union:false});
ok("old-FourEdge-qualified",j.source_status_qualification.includes("first-native proof failure")&&j.source_status_qualification.includes("164eb703"),j.source_status_qualification);
const source=payloads.source.text,composition=payloads.composition.text;
for(const token of ["(hw : 3≤(R 0).length)","(hw : 4≤(R 0).length)","cropped15 : ∀ j, 9≤j → j≤10","crop22 : 12=(A 22 8+1)%10+(16+H 22 8)%10","(u=17 ∨ u=19 ∨ u=21) → H u 8=1","have source7 : cell (fullRow k R u) 7=7","have target7 : cell (fullRow k R (u+1)) 7=16","have low7 : lowAt (fullRow k R u) (rightFrameAt u).lowIn 7=1","have target : cell (fullRow k R 23) 7=12","A 16 8=11 ∧ A 16 9≤4","have b17 : A 17 9≤6"])ok("actual-clock-contract:"+token,source.includes(token),token);
for(const token of ["(hk : 0<k)","ReturningRightCaps (304*k) R","(hn : 3≤n)","2+n+3=(R 0).length","(hrun : ∀ i, i<n","(heven : n%2=0)","(hleading :","(hresidue : cell (fullRow k R 6) 10%9=1)"])ok("composition-premise:"+token,apis.composition.public_types[0].header.includes(token),token);
const priorClock=P.declarations(payloads.prior_composition.text).find(x=>x.name==="returning_even_margin_two_residue_one_surviving_clock").header;
const currentClock=apis.composition.public_types[0].header;
ok("composition-identical-premise-block",priorClock.slice(priorClock.indexOf("    (k :"),priorClock.indexOf(" :\n    (cell"))===currentClock.slice(currentClock.indexOf("    (k :"),currentClock.lastIndexOf(" : False")),apis.composition.public_types[0].header_pin);
const lit=JSON.parse(payloads.literal_clock.text),zd=P.declarations(payloads.zero_cycle.text),rd=P.declarations(payloads.rotation.text),fd=P.declarations(payloads.frames.text);
const even=zd.find(x=>x.name==="eightEven").definition.match(/\[([^\]]+)\]/)[1].split(",").map(Number),odd=zd.find(x=>x.name==="eightOdd").definition.match(/\[([^\]]+)\]/)[1].split(",").map(Number);
const frameRows=fd.find(x=>x.name==="frames").definition.match(/\{[^{}]+\}/g);
ok("literal-phase-definition",rd.find(x=>x.name==="phase").definition==="def phase (t : Nat) : Nat := t%304",true);
ok("literal-shift-definition",rd.find(x=>x.name==="shift").definition==="def shift (t : Nat) : Nat := (10*phase t/76)%8",true);
function word(u){const v=u%304,s=Math.floor(10*v/76)%8,b=v%2===0?even:odd;return b.slice(s).concat(b.slice(0,s));}
function low(u){const v=u%304,s=Math.floor(10*v/76)%8;return(v%2===0?[1,0,1,0,0,0,1,1]:[0,1,0,1,1,1,0,0])[s];}
for(const f of lit.facts){
 const w=word(f.phase),scans=[low(f.phase)];for(const a of w)scans.push(Math.floor((a+scans.at(-1))/10));
 const frame=frameRows[f.phase%76],left=frame.match(/targetLeft := \[([^\]]*)\]/)[1].trim(),crop=left?left.split(",").length:0;
 ok("literal-clock:"+f.phase,eq(w,f.word)&&frame===f.frame_literal&&crop===f.crop&&low(f.phase)===f.low_in&&scans[7]===f.low7&&scans[8]===f.low8&&w[7]===f.bulk7&&word(f.phase+1)[7]===f.next_bulk7,f);
}
const scalar=JSON.parse(payloads.bounded_checks.text);
ok("bounded-attachment-count",scalar.phase13_attachment.length===16,16);
for(const [index,c]of scalar.phase13_attachment.entries()){
 for(const stage of c.stages){
  const a=stage.row,L=[stage.low[0]],H=Array(a.length+1);H[a.length]=stage.high.at(-1);
  for(const v of a)L.push(Math.floor((v+L.at(-1))/10));
  for(let i=a.length-1;i>=0;i--)H[i]=Math.floor((a[i]+H[i+1])/10);
  const out=a.map((v,i)=>(v+L[i])%10+(stage.phase%2===0?((i? a[i-1]:0)+H[i])%10:(v+H[i+1])%10));
  ok("bounded-stage:"+index+":"+stage.phase,eq(L,stage.low)&&eq(H,stage.high)&&eq(out,stage.raw_output),{phase:stage.phase,mask:c.mask,row:a,out});
 }
 const p=c.phase16_prefix;
 ok("bounded-attachment-conclusion:"+index,c.status==="PASS"&&(c.phase13_third===9?(p[0]===7||p[0]===9):(p[0]===11&&p[1]<=4)),{phase13_third:c.phase13_third,phase16:p});
}
ok("bounded-late-count",scalar.late_first_clock.length===256,256);
for(const [i,c]of scalar.late_first_clock.entries()){
 let a=c.a16;const rows=[{phase:16,first:a}],ports=[];
 for(let u=16;u<=21;u++){
  const h=(c.mask>>(u-16))&1;
  if(u%2)ports.push({phase:u,actual_entering_reverse:Math.floor((a+h)/10)});
  a=u%2?(a%10+(a+h)%10):((a+1)%10+(16+Math.floor((a+h)/10))%10);
  rows.push({phase:u+1,first:a});
 }
 const h22=(c.mask>>6)&1,out=(a+1)%10+(16+Math.floor((a+h22)/10))%10,all=ports.every(x=>x.actual_entering_reverse===1);
 ok("bounded-late-implication:"+i,eq(rows,c.rows)&&eq(ports,c.oddPorts)&&out===c.output22&&all===c.all_odd_ports_one&&(!all||out!==12),{a16:c.a16,mask:c.mask,all_odd_ports_one:all,output22:out});
}
return {schema:"e8-fifteen-late-crop-static-checks-v1",status:"PASS_SOURCE_TEXT_API_DEPENDENCIES_ONLY_UNCOMPILED",checks,check_count:checks.length,failures:0,native_execution:false,original_acquisition:false,ref_writes:false};
})