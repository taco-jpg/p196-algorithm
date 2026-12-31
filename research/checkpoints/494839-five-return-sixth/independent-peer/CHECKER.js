function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}


const parseSource = function(raw,module){
 const chars=raw.split("");let i=0,depth=0,inString=false;
 while(i<raw.length){
  if(depth){
   if(raw.slice(i,i+2)==="/-"){chars[i]=" ";chars[i+1]=" ";depth++;i+=2;continue;}
   if(raw.slice(i,i+2)==="-/"){chars[i]=" ";chars[i+1]=" ";depth--;i+=2;continue;}
   if(raw[i]!=="\n"&&raw[i]!=="\r")chars[i]=" ";i++;continue;
  }
  if(inString){if(raw[i]==="\\"){i+=2;continue;}if(raw[i]==='"')inString=false;i++;continue;}
  if(raw[i]==='"'){inString=true;i++;continue;}
  if(raw.slice(i,i+2)==="/-"){chars[i]=" ";chars[i+1]=" ";depth=1;i+=2;continue;}
  if(raw.slice(i,i+2)==="--"){while(i<raw.length&&raw[i]!=="\n"){chars[i]=" ";i++;}continue;}
  i++;
 }
 const masked=chars.join("");
 const starts=[...masked.matchAll(/^(?:(private|protected)\s+)?(theorem|lemma|def|abbrev|structure|inductive|elab)\s+("[^"]+"|[^\s(:]+)/gm)];
 const namespace=[...masked.matchAll(/^namespace\s+([^\n]+)$/gm)][0]?.[1].trim()||"";
 const decls=starts.map((m,j)=>{
  let next=starts[j+1]?.index??raw.length;
  const suffix=masked.slice(m.index,next);
  const stop=suffix.search(/^(?:#print\b|end(?:\s|$)|namespace\b)/m);if(stop>=0)next=m.index+stop;
  const semanticEnd=m.index+masked.slice(m.index,next).trimEnd().length;
  const body=raw.slice(m.index,semanticEnd);
  const code=masked.slice(m.index,semanticEnd);
  let par=0,brack=0,brace=0,angle=0,string=false,separator=-1;
  for(let k=0;k<code.length-1;k++){
   const c=code[k];
   if(string){if(c==="\\"){k++;continue;}if(c==='"')string=false;continue;}
   if(c==='"'){string=true;continue;}
   if(c==="(")par++;else if(c===")")par--;else if(c==="[")brack++;else if(c==="]")brack--;else if(c==="{")brace++;else if(c==="}")brace--;else if(c==="⟨")angle++;else if(c==="⟩")angle--;
   if(par===0&&brack===0&&brace===0&&angle===0&&code.slice(k,k+2)===":="){separator=k;break;}
  }
  const name=m[3].replace(/^"|"$/g,"");
  let header=separator>=0?body.slice(0,separator).trimEnd():body.trimEnd();
  const equationStart=code.search(/^\s+\|/m);if(equationStart>=0&&(separator<0||equationStart<separator))header=body.slice(0,equationStart).trimEnd();
  if(m[2]==="structure"||m[2]==="inductive"){const w=code.search(/\bwhere\b/);if(w>=0)header=body.slice(0,w).trimEnd();}
  if(m[2]==="elab"){const e=body.indexOf("=>");if(e>=0)header=body.slice(0,e).trimEnd();}
  return {module,name,qualified_name:m[2]==="elab"?name:namespace+"."+name,kind:m[2],visibility:m[1]||"public",start:m.index,end:semanticEnd,body,code,header};
 });
 return {masked,namespace,declarations:decls,imports:[...masked.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1].trim()),options:[...masked.matchAll(/^set_option [^\n]+$/gm)].map(x=>x[0].trim()),audits:[...masked.matchAll(/^#print axioms [^\n]+$/gm)].map(x=>x[0].trim())};
};

const checkEarlyForward = function(input,H,parse){
 const checks=[];const add=(group,id,ok,detail)=>checks.push({group,id,ok:!!ok,...(detail===undefined?{}:{detail})});
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const pinEq=(x,y)=>!!x&&!!y&&["git_blob","bytes","sha256"].every(k=>x[k]===y[k]);
 const api=input.api,inv=input.inverse;
 const ws=new Map(api.whole_sources.map(x=>[x.module,x]));
 const parsed=new Map(api.whole_sources.map(x=>[x.module,parse(x.full_source,x.module)]));
 const nodes=new Map(api.current_boundary.nodes.map(x=>[x.module,x]));
 const reg=new Map(input.registry.map(x=>[x.module,x]));
 const disp=new Map(input.record.dispositions.map(x=>[x.module,x]));
 const consumed=new Set(input.ledger.consumed_source_ids);
 add("identity","whole-api-pin",pinEq(H.textPin(input.api_raw),input.api_pin));
 add("identity","whole-inverse-pin",pinEq(H.textPin(input.inverse_raw),input.inverse_pin));
 add("identity","77-unique-whole-sources",ws.size===77&&ws.size===api.whole_sources.length);
 add("identity","598-unique-graph-nodes",nodes.size===598&&nodes.size===api.current_boundary.nodes.length);
 for(const s of api.whole_sources){
  const p=parsed.get(s.module),n=nodes.get(s.module);
  add("source",s.module+":whole-pin",pinEq(H.textPin(s.full_source),s.source));
  add("source",s.module+":imports",eq(p.imports,s.imports));
  add("source",s.module+":graph-pin",pinEq(n?.source,s.source));
  add("source",s.module+":graph-imports",eq(n?.imports,s.imports));
 }
 for(const s of api.subjects){
  const exact=input.exact_subjects.find(x=>x.module===s.module);
  const p=parsed.get(s.module);
  add("own",s.module+":remote-whole",exact?.raw===s.full_source&&pinEq(exact?.pin,s.source));
  add("own",s.module+":options",eq(p.options,s.options));
  add("own",s.module+":audits",eq(p.audits,s.literal_ordered_audits));
  add("own",s.module+":unconsumed",!consumed.has(s.source.git_blob)&&!reg.has(s.module)&&!disp.has(s.module));
  add("own",s.module+":no-placeholder",!/\b(sorry|admit|unsafe)\b/.test(p.masked));
  add("own",s.module+":no-source-evaluation",!/#(?:eval|reduce)|native_decide/.test(p.masked));
  for(const ar of s.audit_records){
   const d=p.declarations.find(d=>d.name===ar.name);
   add("audit",s.module+":"+ar.name+":public",d?.visibility==="public"&&ar.visibility==="public");
   add("audit",s.module+":"+ar.name+":exact-name",ar.expected_printed_name===d?.qualified_name&&ar.qualified_name===d?.qualified_name);
   add("audit",s.module+":"+ar.name+":literal",p.audits.includes(ar.command)&&ar.command==="#print axioms "+ar.name);
  }
 }
 const sets=[["own-contract",api.own_declarations],["retained-contract",api.retained_defining_contracts],["direct-contract",api.direct_contracts]];
 for(const [group,rows] of sets)for(const d of rows){
  const s=ws.get(d.module),p=parsed.get(d.module)?.declarations.find(x=>x.name===d.name);
  const e=parse(d.full_declaration,d.module).declarations[0];
  const id=d.module+":"+d.name;
  add(group,id+":source",pinEq(d.source,s?.source));
  add(group,id+":whole-declaration-id",pinEq(H.textPin(d.full_declaration),d.declaration_identity));
  add(group,id+":complete-code",!!p&&p.code===e?.code);
  add(group,id+":header",!!p&&(p.header===d.full_type||(["structure","inductive"].includes(p.kind)&&p.body.trimEnd()===d.full_type.trimEnd())));
  add(group,id+":name",p?.name===d.name&&p?.qualified_name===d.qualified_name);
  add(group,id+":kind",p?.kind===d.kind);
  add(group,id+":visibility",p?.visibility===d.visibility);
  add(group,id+":source-offset",p?.start===d.source_start_utf16);
 }
 const graphCounts={};
 for(const n of nodes.values()){
  const r=reg.get(n.module),d=disp.get(n.module);
  if(r){
   add("current-boundary",n.module+":accepted-source",pinEq(n.source,r.source));
   add("current-boundary",n.module+":accepted-imports",eq(n.imports,r.imports));
   add("current-boundary",n.module+":accepted-object",!!r.object?.sha256&&Number.isInteger(r.object?.bytes));
   graphCounts.accepted1073=(graphCounts.accepted1073||0)+1;
  }else if(d){
   add("current-boundary",n.module+":original61-source",pinEq(n.source,d.source));
   add("current-boundary",n.module+":classified",["EXPLICIT_UNINVOKED","CONSUMED_COMPLETE_REJECTED"].includes(d.classification));
   add("current-boundary",n.module+":consumption",consumed.has(n.source.git_blob)===(d.classification==="CONSUMED_COMPLETE_REJECTED"));
   const k=d.classification==="EXPLICIT_UNINVOKED"?"explicit_uninvoked61":"rejected61_held";
   graphCounts[k]=(graphCounts[k]||0)+1;
  }else{
   add("current-boundary",n.module+":outside61-unconsumed",!consumed.has(n.source.git_blob));
   graphCounts.outside61=(graphCounts.outside61||0)+1;
  }
  for(const imp of n.imports)add("import",n.module+"->"+imp,imp.startsWith("P196.")?nodes.has(imp):api.current_boundary.sdk_modules.includes(imp));
 }
 const expectedEdges=[...nodes.values()].flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"})));
 const edgeKey=x=>x.from+"\t"+x.to+"\t"+x.kind;
 add("graph","exact-edge-set",eq(expectedEdges.map(edgeKey).sort(),api.current_boundary.edges.map(edgeKey).sort()));
 const order=new Map(api.current_boundary.topological_modules.map((m,i)=>[m,i]));
 add("graph","complete-topology",order.size===nodes.size&&[...nodes.keys()].every(m=>order.has(m)));
 for(const e of expectedEdges.filter(e=>e.kind==="project"))add("topological-edge",e.from+"->"+e.to,order.get(e.to)<order.get(e.from));
 const reached=new Set();
 const walk=m=>{if(reached.has(m))return;reached.add(m);for(const i of nodes.get(m)?.imports||[])if(i.startsWith("P196."))walk(i);};
 for(const s of api.subjects)walk(s.module);
 add("graph","exact-own-reachable-cone",reached.size===nodes.size&&[...nodes.keys()].every(m=>reached.has(m)));
 add("graph","no-declared-missing-or-cycles",api.current_boundary.missing.length===0&&api.current_boundary.cycles.length===0);
 for(const al of api.direct_private_helper_bindings){
  const binding=ws.get(al.binding_module),target=ws.get(al.target_module),local=api.own_declarations.find(x=>x.name===al.local_alias);
  const targetDecl=parsed.get(al.target_module)?.declarations.find(x=>x.name===al.target_name);
  add("alias",al.local_alias+":binding-source",pinEq(binding?.source,al.binding_source));
  add("alias",al.local_alias+":target-source",pinEq(target?.source,al.target_source));
  add("alias",al.local_alias+":binding-full",binding?.full_source.includes(al.full_binding));
  add("alias",al.local_alias+":module-name",al.full_binding.includes("`"+al.target_module));
  add("alias",al.local_alias+":qualified-target",al.full_binding.includes("`"+al.target_qualified_name));
  add("alias",al.local_alias+":target-private",targetDecl?.visibility==="private");
  add("alias",al.local_alias+":target-body",targetDecl?.code===parse(al.target_declaration.full_declaration,al.target_module).declarations[0]?.code);
  add("alias",al.local_alias+":local-body",local?.full_declaration===al.local_declaration.full_declaration);
 }
 add("inverse","two-new-files",inv.operations.length===2&&inv.reverse.length===2);
 for(let i=0;i<inv.operations.length;i++){
  const op=inv.operations[i],s=api.subjects.find(s=>s.relative_source===op.path),rev=inv.reverse[inv.operations.length-1-i];
  add("inverse",op.path+":new-before-null",op.before===null);
  add("inverse",op.path+":exact-after",op.after===s?.full_source&&pinEq(H.textPin(op.after),op.after_identity));
  add("inverse",op.path+":whole-reverse",rev?.path===op.path&&rev?.before===op.after&&rev?.after===null&&pinEq(rev?.before_identity,op.after_identity));
 }
 for(const p of inv.preserved_partials)add("inverse","preserved-partial:"+p.source.git_blob,pinEq(H.textPin(p.full_source),p.source));
 for(const p of inv.untouched_parent_sources)add("inverse","untouched-parent:"+p.module,pinEq(ws.get(p.module)?.source,p.source));
 add("overlay","b91c-pin",pinEq(H.textPin(input.parent_overlay_raw),api.parent_metadata_overlay.authority));
 add("overlay","b91c-two-updates",eq(input.parent_overlay.updates,api.parent_metadata_overlay.updates));
 const fixed=api.retained_defining_contracts.find(d=>d.qualified_name==="W20ScalarT240.Terminal69FiveFourteenNextThirteen.selected_of_equations");
 add("overlay","complete-record-conclusion",fixed?.full_type===input.parent_overlay.updates[0].after&&fixed.full_type.endsWith("p2:=p2}"));
 add("canonical","registry1073",input.registry.length===1073);
 add("canonical","ledger756",input.ledger.count===756&&input.ledger.consumed_source_ids.length===756&&consumed.size===756);
 add("canonical","root-adopted",input.record.status==="COMPLETE_ORIGINAL61_ROOT_ADOPTED");
 add("canonical","record-registry-pin",pinEq(input.record.accepted_registry_after,input.canonical_pins.registry));
 add("canonical","record-consumption-pin",pinEq(input.record.consumption_after,input.canonical_pins.consumption));
 add("canonical","adoption-registry-pin",pinEq(input.adoption.accepted_registry_after,input.canonical_pins.registry));
 add("canonical","adoption-consumption-pin",pinEq(input.adoption.consumption_after,input.canonical_pins.consumption));
 add("canonical","20-4-52",input.record.counts.pass===20&&input.record.counts.rejected===4&&input.record.counts.uninvoked===52&&input.record.counts.unknown===0);
 add("canonical","598-status-sum",Object.values(graphCounts).reduce((a,b)=>a+b,0)===598);
 for(const repair of input.repairs){
  const n=nodes.get(repair.module),d=disp.get(repair.module);
  const old=parse(repair.old_full_source,repair.module),fresh=parse(repair.full_source,repair.module);
  add("repair-overlay",repair.module+":historical-source",pinEq(n?.source,repair.parent)&&pinEq(H.textPin(repair.old_full_source),repair.parent));
  add("repair-overlay",repair.module+":current-source",pinEq(H.textPin(repair.full_source),repair.current));
  add("repair-overlay",repair.module+":consumed-old-fresh-new",consumed.has(repair.parent.git_blob)&&!consumed.has(repair.current.git_blob));
  add("repair-overlay",repair.module+":actual-rejection",d?.classification==="CONSUMED_COMPLETE_REJECTED"&&d.index===repair.original61_index);
  add("repair-overlay",repair.module+":imports-options-audits",eq(old.imports,fresh.imports)&&eq(old.options,fresh.options)&&eq(old.audits,fresh.audits));
  add("repair-overlay",repair.module+":all-headers",eq(old.declarations.map(d=>[d.name,d.header]),fresh.declarations.map(d=>[d.name,d.header])));
 }
 const norm=s=>s.replace(/\s+/g," ").trim();
 const own=api.own_declarations.find(d=>d.name==="caps_phase57_five_seventeen_four69two_seventh69_five_return_sixth_profile");
 const parent=api.retained_defining_contracts.find(d=>d.qualified_name==="W20ScalarT240.Terminal69FiveSeventhNextPhase2.caps_phase57_five_seventeen_four69two_seventh69_five_return_profile");
 const binders=s=>s.slice(s.indexOf("\n"),s.indexOf(" :\n    ∃"));
 add("caller","unchanged-entry-premises",norm(binders(own.full_type))===norm(binders(parent.full_type))&&norm(binders(own.full_type))===norm(api.original_caller.inherited_exact));
 add("caller","105-original-names",api.witnesses.original_names.length===105&&new Set(api.witnesses.original_names).size===105);
 const actual=api.subjects.find(s=>s.module.endsWith("Actual")).full_source;
 add("caller","105-prior-application",actual.includes("prior : Terminal69FiveSeventhNextPhase2.OriginalProfile "+api.witnesses.original_application));
 add("caller","wrapped-base-guard",actual.includes("width rows hc (nextBase base) (nextBase_allowed base hb) hw5"));
 add("caller","same-early16",actual.includes("sixone.prior.prior.incoming")&&actual.includes("b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10"));
 add("caller","four-fresh-nat",eq(api.witnesses.new_conditional_nat,["z2","x3","y4","u5"]));
 add("caller","four-fresh-bits",eq(api.witnesses.new_conditional_bits,["I2cut5","I3cut5","I4cut5","I5cut4"]));
 const fields=["I2.val=H rows base 2 5","I3.val=H rows base 3 5","I4.val=H rows base 4 5","I5.val=H rows base 5 4","C.val=0","a5.val=1"];
 for(const f of fields)add("caller","exact-cut:"+f,actual.includes(f));
 add("caller","internal-width",actual.includes("Nat.le_trans (by decide : 5≤9) seed.width_nine"));
 const groups={};for(const c of checks){groups[c.group]??={checks:0,failures:0};groups[c.group].checks++;if(!c.ok)groups[c.group].failures++;}
 return {schema:"INDEPENDENT_EARLY_FORWARD_STATIC_CHECKS_V1",checks,counts:{checks:checks.length,failures:checks.filter(c=>!c.ok).length},groups,graph_counts:graphCounts,findings:checks.filter(c=>!c.ok),execution:{lean:0,finite_certificate_evaluations:0,provider_invocations:0,native:0}};
};

// Invoke only on the exact pinned review inputs. No Lean/compiler/native invocation or finite mathematical evaluation.
