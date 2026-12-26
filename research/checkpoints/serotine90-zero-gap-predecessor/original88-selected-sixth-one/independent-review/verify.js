
function f13NamedDefinition(source,name){
 const masked=u0Mask(source),needle=new RegExp("^def "+name+"\\b","gm"),hits=[...masked.matchAll(needle)];
 if(hits.length!==1)throw Error("Expected one selected definition: "+name);
 const start=hits[0].index,tail=masked.slice(start+1),next=tail.search(/\n(?:private\s+)?(?:lemma|theorem|def|example|end)\b/);
 const body=source.slice(start,next<0?source.length:start+1+next);
 const ds=u0Decls(body);
 if(ds.length!==1||ds[0].name!==name||ds[0].kind!=="def")throw Error("Selected definition boundary differs: "+name);
 return ds[0];
}

function u0Mask(s){
 let out="",depth=0,line=false,str=false,escape=false;
 for(let i=0;i<s.length;i++){
  const c=s[i],n=s[i+1];
  if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
  if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
  if(str){out+=c;if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')str=false;continue;}
  if(c==='"'){str=true;out+=c;}
  else if(c==="/"&&n==="-"){depth=1;out+="  ";i++;}
  else if(c==="-"&&n==="-"){line=true;out+="  ";i++;}
  else out+=c;
 }
 if(depth||str)throw Error("Unclosed Lean comment/string");
 return out;
}
function u0Tokens(s){
 const c=u0Mask(s),r=/[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|:=|=>|<=|>=|[^\s]/gu;
 return [...c.matchAll(r)].map(m=>({v:m[0],a:m.index,b:m.index+m[0].length}));
}
function u0Norm(s){return u0Tokens(s).map(t=>t.v).join(" ");}
function u0Pairs(ts){
 const p=new Map(),st=[],open={"(":")","[":"]","{":"}","⟨":"⟩"},close=new Set(Object.values(open));
 for(let i=0;i<ts.length;i++){const x=ts[i].v;if(open[x])st.push(i);else if(close.has(x)){const k=st.pop();if(k===undefined||open[ts[k].v]!==x)throw Error("Mismatched delimiter");p.set(k,i);}}
 if(st.length)throw Error("Unclosed delimiter");return p;
}
function u0Expr(s){
 const ts=u0Tokens(s),pairs=u0Pairs(ts);
 function parse(a,b){
  while(a<b&&ts[a].v==="("&&pairs.get(a)===b-1){a++;b--;}
  const raw=a<b?s.slice(ts[a].a,ts[b-1].b):"";
  if(a>=b)return {kind:"empty",raw};
  if(ts[a].v==="∃"||ts[a].v==="∀"){
   let comma=-1;
   for(let i=a+1;i<b;i++){if(pairs.has(i)){i=pairs.get(i);continue;}if(ts[i].v===","){comma=i;break;}}
   if(comma<0)throw Error("Missing quantifier comma");
   return {kind:ts[a].v,raw,binder:s.slice(ts[a+1].a,ts[comma].a).trim(),body:parse(comma+1,b)};
  }
  const first={};
  for(let i=a;i<b;i++){if(pairs.has(i)){i=pairs.get(i);continue;}const v=ts[i].v;if(v==="∃"||v==="∀")break;if(["↔","→","∨","∧"].includes(v)&&first[v]===undefined)first[v]=i;}
  for(const v of ["↔","→","∨","∧"])if(first[v]!==undefined){const i=first[v];return {kind:v,raw,left:parse(a,i),right:parse(i+1,b)};}
  return {kind:"atom",raw};
 }
 return parse(0,ts.length);
}
function u0Shape(n){if(n.kind==="atom")return ["atom",u0Norm(n.raw)];if(n.kind==="empty")return ["empty"];if(["∃","∀"].includes(n.kind))return [n.kind,u0Norm(n.binder),u0Shape(n.body)];return [n.kind,u0Shape(n.left),u0Shape(n.right)];}
function u0Eq(a,b){return JSON.stringify(u0Shape(u0Expr(a)))===JSON.stringify(u0Shape(u0Expr(b)));}
function u0Flat(n,k="∧"){return n.kind===k?[n.left,...u0Flat(n.right,k)]:[n];}
function u0Decls(s){
 const clean=u0Mask(s),re=/^(?:(private)\s+)?(theorem|lemma|def|example)(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?/gm,ms=[...clean.matchAll(re)].filter(m=>m[2]==="example"||m[3]);
 return ms.map((m,j)=>{
  const begin=m.index,kind=m[2],name=kind==="example"?"example"+j:m[3];
  let end=ms[j+1]?.index??s.length;
  for(const q of [/^#print\b/gm,/^end(?:\s|$)/gm]){q.lastIndex=begin;const z=q.exec(clean);if(z&&z.index<end)end=z.index;}
  const segment=s.slice(begin,end).trimEnd(),ts=u0Tokens(segment),pairs=u0Pairs(ts);
  let colon=-1,assign=-1;
  for(let i=0;i<ts.length;i++){if(pairs.has(i)){i=pairs.get(i);continue;}if(ts[i].v===":"&&colon<0)colon=i;if(ts[i].v===":="){assign=i;break;}}
  if(colon<0||assign<0)throw Error("Missing declaration boundaries "+name);
  const prefix=segment.slice(0,ts[colon].a).trimEnd(),header=segment.slice(0,ts[assign].a).trimEnd(),result=segment.slice(ts[colon].b,ts[assign].a).trim();
  const args=[];
  for(let i=0;i<colon;i++){
   if(!["(","{"].includes(ts[i].v))continue;
   const end=pairs.get(i);if(end===undefined)throw Error("Binder unmatched");
   let c=-1;for(let k=i+1;k<end;k++){if(pairs.has(k)){k=pairs.get(k);continue;}if(ts[k].v===":"){c=k;break;}}
   if(c<0)throw Error("Binder type missing "+name);
   const names=ts.slice(i+1,c).map(t=>t.v),type=segment.slice(ts[c].b,ts[end].a).trim();
   for(const name of names)args.push({name,type});
   i=end;
  }
  return {name,kind,private:!!m[1],line:s.slice(0,begin).split("\n").length,body:segment,header,prefix,result,args,proof:segment.slice(ts[assign].a)};
 });
}
function u0Rename(s,m){return u0Tokens(s).map(t=>Object.prototype.hasOwnProperty.call(m,t.v)?m[t.v]:t.v).join(" ");}

function f13Spine(n){
 const out=[];
 function go(x){if(x.kind==="∃"){out.push({kind:"witness",raw:x.binder});go(x.body);}else if(x.kind==="∧"){out.push({kind:"fact",raw:x.left.raw});go(x.right);}else out.push({kind:"fact",raw:x.raw});}
 go(n);return out;
}
function f13Witnesses(spine){
 return spine.filter(x=>x.kind==="witness").flatMap(x=>{
  const b=x.raw.trim(),h=b.startsWith("(")||b.startsWith("{")?b:"("+b+")";
  return u0Decls("theorem witness "+h+" : True := by trivial")[0].args;
 });
}
function f13Tuple(proof,first,last){
 const re=new RegExp("exact\\s+⟨"+first+",[\\s\\S]*?"+last+"⟩\\s*$");
 const m=proof.match(re);if(!m)throw Error("Full constructor not found");
 const raw=m[0];return {raw,terms:raw.slice(raw.indexOf("⟨")+1,raw.lastIndexOf("⟩")).split(",").map(x=>x.trim())};
}

function verifyF13Independent(I){
 const U=new Function(I.raw_byte_utility+";return P196RawDataBytes;")(),id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const rows=[],ck=(group,name,pass)=>rows.push({group,name,pass:!!pass}),matches=(raw,pin)=>{const r=id(raw);return r.computed_git_blob===(pin.git_blob??pin.computed_git_blob)&&(pin.bytes===undefined||r.bytes===pin.bytes)&&(pin.sha256===undefined||r.sha256===pin.sha256);};
 const fixed={input:"a0f6dc5c18dcb6d36380acc9815f9456c4c23e48",verifier:"7cd996b4ae4b4df87714ea40d8380e9f4ea54197",checks:"95d435949096511fe9901ef220d15b6bf03b6448",index:"d2795e22bbff337d520ab22c68f940fd03a88c98"};
 for(const [k,sha] of Object.entries(fixed))ck("immutable_inputs",k,id(I["author_"+k+"_text"]).computed_git_blob===sha&&matches(I["author_"+k+"_text"],I.recorded_inputs[k]));
 const A=JSON.parse(I.author_input_text),index=JSON.parse(I.author_index_text),F=A.files,types=JSON.parse(F.types.content),api=JSON.parse(F.api.content),closure=JSON.parse(F.closure.content),contract=JSON.parse(F.contract.content);
 for(const [k,f] of Object.entries(F))ck("immutable_inputs","selected "+k,matches(f.content,f));
 for(const k of ["source","audit","types","api"])ck("immutable_inputs","unchanged parent "+k,matches(A.parent[k].content,A.parent[k]));
 ck("immutable_inputs","author parser identity",matches(A.parser.raw,A.parser));
 ck("immutable_inputs","author byte utility identity",matches(A.byte_utility.raw,A.byte_utility));
 const source=F.source.content,audit=F.audit.content,ds=u0Decls(source),d=ds.find(x=>x.name==="original88_retained_donor_sixth_parameter_one_of_first_bit_zero"),p=u0Decls(A.parent.source.content).find(x=>x.name==="original88_retained_donor_sixth_departure_of_first_bit_zero"),examples=u0Decls(audit),a=examples[0];
 ck("interface","one public18 and no private declaration",ds.length===1&&!d.private&&d.args.length===18);
 ck("interface","selected source82091 and audit e543",F.source.git_blob==="82091ca43fcf6ff6f4a08db3e18467c4bac57de7"&&F.audit.git_blob==="e543161ad034c169141ddef2c90505058eed3bd9");
 ck("interface","unchanged immediate e725 parent and428 review",A.parent.source.git_blob==="e725e8b9a0f19376ba57db2c086706f04b4d803c"&&A.parent.modified===false&&A.parent.independent_index==="c16c78ee40f49fff3c3af05daa799733dbdb1c38"&&A.parent.independent_checks===428);
 ck("interface","complete caller prefix unchanged",d.prefix.replace(d.name,p.name)===p.prefix);
 for(let i=0;i<18;i++)ck("interface","literal caller input"+(i+1),same(d.args[i],p.args[i]));
 ck("interface","free u17c and f13 preserved",u0Eq(d.args.find(x=>x.name==="u17c").type,"Nat")&&u0Eq(d.args.find(x=>x.name==="f13").type,"Nat"));
 ck("interface","old selected-w1 caller remains explicit",d.args.at(-1).name==="hwOne"&&u0Eq(d.args.at(-1).type,"w17c=1"));
 ck("interface","no new late110 or forward row caller",!d.args.some(x=>/\b110\b/.test(x.type)||["hr","hr2","hrHigh3"].includes(x.name)));
 ck("interface","one full imported example",examples.length===1&&a.args.length===18);
 ck("interface","full audit telescope and conclusion literal",same(a.args,d.args)&&a.result===d.result&&a.header.replace(/^example/,"theorem "+d.name)===d.header);
 ck("interface","audit exact complete18 application",u0Norm(a.proof)===u0Norm(":= by exact "+d.name+" t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne"));
 ck("interface","full API and types",types.full_header===d.header&&types.full_result===d.result&&same(types.arguments,d.args)&&api.endpoints.length===1&&api.endpoints[0].full_header===d.header&&api.endpoints[0].result===d.result&&same(api.endpoints[0].arguments,d.args));
 ck("interface","full parent header preserved in API/types",types.parent_full_header===p.header&&api.public_parent.full_header===p.header&&api.public_parent.explicit_arguments===18);
 const po=u0Flat(u0Expr(p.result)),no=u0Flat(u0Expr(d.result));
 ck("preservation","15 outer clauses retained",po.length===15&&no.length===15);
 for(let i=0;i<14;i++)ck("preservation","literal outer clause"+(i+1),po[i].raw===no[i].raw);
 ck("preservation","same u0 implication retained",po[14].kind==="→"&&no[14].kind==="→"&&po[14].left.raw===no[14].left.raw&&u0Eq(no[14].left.raw,"u17c=0"));
 const ps=f13Spine(po[14].right),ns=f13Spine(no[14].right),pw=f13Witnesses(ps),nw=f13Witnesses(ns);
 ck("preservation","four grouped existentials with12 same witnesses",same(pw,nw)&&pw.length===12&&same(nw.map(x=>x.name),["d","p","e","f","q","v","V","a","b","c","h","i"]));
 ck("preservation","95 old facts and15 added",ps.filter(x=>x.kind==="fact").length===95&&ns.filter(x=>x.kind==="fact").length===110&&ps.length===99&&ns.length===114);
 for(let i=0;i<99;i++)ck("preservation","literal retained grouped term"+(i+1),same(ps[i],ns[i]));
 ck("preservation","types record both exact spines",same(ps,types.parent_guarded_spine)&&same(ns,types.guarded_spine));
 const W="(((K-1)-1)-1)",extra=[
 "carry (columnSum q "+W+") ("+W+"-6) = 0",
 "carry (columnSum p "+W+") ("+W+"-6) = 1",
 "carry (columnSum q "+W+") 6 = 0",
 "carry (columnSum p "+W+") 6 = 1",
 "8 ≤ columnSum q "+W+" 6",
 "columnSum q "+W+" 6 ≤ 9",
 "carry (columnSum q "+W+") 7 = 0",
 "columnSum p "+W+" 6 = 2 * columnSum q "+W+" 6 + carry (columnSum q "+W+") ("+W+"-7)",
 "16 ≤ columnSum p "+W+" 6",
 "columnSum p "+W+" 6 ≤ 18",
 "carry (columnSum p "+W+") 7 = 1",
 "columnSum d "+W+" 6 + 19 = 2 * columnSum p "+W+" 6 + carry (columnSum p "+W+") ("+W+"-7)",
 "13 ≤ columnSum d "+W+" 6",
 "carry (columnSum d "+W+") ("+W+"-6) = 1",
 "f13 = 1"];
 for(let i=0;i<15;i++)ck("new_facts","physical result"+(i+1),ns[i+99].kind==="fact"&&u0Eq(ns[i+99].raw,extra[i])&&types.new_physical_fields[i]===extra[i]);
 const tail="i = 5 ∧ columnSum v V 5 = 18";
 ck("preservation","whole result is one exact fifteen-field append",p.result.split(tail).length===2&&d.result===p.result.replace(tail,tail+" ∧\n        "+extra.join(" ∧\n        ")));
 const pt=f13Tuple(p.proof,"d","hOldestEighteen"),nt=f13Tuple(d.proof,"d","exitFOne");
 ck("constructor","107 to122 same ordered terms",pt.terms.length===107&&nt.terms.length===122);
 for(let i=0;i<107;i++)ck("constructor","retained term"+(i+1),pt.terms[i]===nt.terms[i]);
 const newTerms=["exitAlphaZero","exitBetaOne","exitQLow6","exitPLow6","exitQLower","exitQUpper","exitQLow7","exitPFormula","exitPLower","exitPUpper","exitPLow7","exitDFormula","exitDLower","exitDHigh6","exitFOne"];
 ck("constructor","fifteen new physical proof bindings exact",same(nt.terms.slice(107),newTerms));
 const obtained=d.proof.match(/obtain\s+⟨([\s\S]*?)⟩\s*:=\s*hSixth huZero/);
 const guardedObtain=d.proof.slice(d.proof.indexOf("  intro huZero")).match(/obtain\s+⟨([\s\S]*?)⟩\s*:=\s*hSixth huZero/);
 ck("constructor","same107 fields obtained once under u0",!!guardedObtain&&same(guardedObtain[1].split(",").map(x=>x.trim()),pt.terms)&&(d.proof.match(/hSixth huZero/g)||[]).length===1);
 ck("constructor","one full old18 supplier application",(d.proof.match(/original88_retained_donor_sixth_departure_of_first_bit_zero/g)||[]).length===1&&u0Norm(d.proof).includes(u0Norm(p.name+" t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne")));
 const expanded=[];for(const x of ps){if(x.kind==="witness")for(const w of f13Witnesses([x]))expanded.push({kind:"witness",raw:w.name+" : "+w.type});else expanded.push(x);}
 const binding=Object.fromEntries(pt.terms.map((n,i)=>[n,expanded[i]]));
 for(const [n,t] of Object.entries(I.physical_parent_types))ck("physical_context",n+" exact retained type",binding[n]?.kind==="fact"&&binding[n].raw===t);
 ck("physical_context","same original parameter cut",u0Eq(binding.hdHigh6.raw,"carry (columnSum d "+W+") ("+W+"-6)=f13"));
 ck("physical_context","same p low5 is zero",u0Eq(binding.dep_hpLow5Zero.raw,"carry (columnSum p "+W+") 5=0"));
 ck("physical_context","oldest width and room retained",u0Eq(binding.dep_hVQ.raw,"V+1="+W)&&u0Eq(binding.dep_hiRoom.raw,"i+4<V")&&u0Eq(binding.hFirstFive.raw,"i=5"));
 const pool=A.source_closure_bodies,foundation=pool["P196.Foundations.LychrelDigitSums"],firstSource=pool["P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"];
  const profile=f13NamedDefinition(firstSource,"FirstDepartureProfile");
 ck("physical_context","actual departure alpha/beta/gamma definitions",["let α := carry q (W-(i+1))","let β := carry p (W-(i+1))","let γ := carry v (V-(i+1))"].every(x=>u0Norm(profile.body).includes(u0Norm(x))));
 ck("physical_context","exact actual p/d cell identities retained",["p i + 19 = 2*v i + α","d i + 10*(carry p (i+1)+1) = 2*p i + β"].every(x=>u0Norm(profile.body).includes(u0Norm(x))));
  const clock=f13NamedDefinition(pool["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"],"TwoElevenIncomingClockProfile");
 ck("physical_context","clock projection supplies genuine vG/qNG",u0Norm(clock.body).includes(u0Norm("4≤V ∧ 5≤Q ∧ V+1=Q ∧ carry v V=1 ∧ carry q Q=0")));
 for(const x of I.proof_anchors)ck("proof_steps",x.name,u0Norm(d.proof).includes(u0Norm(x.text)));
 ck("proof_steps","two actual nongrowing emissions",(d.proof.match(/:= next_column_no_overflow/g)||[]).length===2);
 ck("proof_steps","one actual delayed growing emission",(d.proof.match(/:= folded_delay_update/g)||[]).length===1&&(d.proof.match(/:= folded_emission_overflow/g)||[]).length===1);
 ck("proof_steps","actual q and d reflected recurrences",(d.proof.match(/:= \(folded_carry_transition/g)||[]).length===2);
 ck("proof_steps","copy before destructuring parent profile and clock",d.proof.includes("have exitProfileCopy := dep_hProfile")&&d.proof.includes("have exitClockCopy := dep_hclock"));
 ck("proof_steps","no fresh witness/canonical selection",!/\b(?:canonical_exists|representation_next|actual_predecessor|Classical\.choose)\b/.test(d.proof));
 for(const h of I.foundation_headers)ck("foundation",h.name+" exact accepted full type",foundation.includes(h.full_header+" :=")&&api.foundation_interfaces.some(f=>f.name===h.name&&f.full_header===h.full_header));
 ck("arithmetic","first18 mass constants",2*18-19===17&&15+10*(1+1)-2*17===1);
 ck("arithmetic","bounded first-port equation selects alpha0 beta1",2*0+1===1&&2*1>1);
 ck("arithmetic","first p quotient endpoints",Math.floor(17/10)===1&&Math.floor(18/10)===1);
 ck("arithmetic","growing18 delayed residue lower8",18%10===8&&19%10===9);
 ck("arithmetic","q lower8 yields p lower16",2*8===16);
 ck("arithmetic","next p quotient endpoints",Math.floor((16+1)/10)===1&&Math.floor((18+1)/10)===1);
 ck("arithmetic","next p mass yields d lower13",2*16-19===13);
 ck("arithmetic","d lower13 requires positive high carry",Math.floor(13/10)>=1);
 ck("arithmetic","width premises suffice for indices6/7",((28-1)-1)-1>6&&5+4+1>6);
 const graphEdges=[],seen=new Set(),modules=closure.nodes.map(n=>n.module);
 ck("closure","26 complete selected source bodies",Object.keys(pool).length===26&&closure.nodes.length===26&&new Set(modules).size===26);
 for(const node of closure.nodes){
  const body=pool[node.module];ck("closure",node.module+" full identity",typeof body==="string"&&matches(body,node));
  const imports=[...u0Mask(body).matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  ck("closure",node.module+" exact imports and resolved order",same(imports,node.imports)&&imports.every(m=>m==="Std"||seen.has(m)));
  graphEdges.push(...imports.filter(m=>m!=="Std").map(to=>({from:node.module,to})));seen.add(node.module);
 }
 ck("closure","38 exact selected project edges",graphEdges.length===38&&same(graphEdges,closure.edges)&&closure.project_edge_count===38);
 ck("closure","complete topological order",same(modules,closure.topological_order)&&closure.root===types.module&&pool[types.module]===source);
 ck("closure","f2aad selected; babc excluded",closure.selected_definition==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4"&&closure.nodes.find(n=>n.module==="P196Research82.Source35OriginalRowIdentification").git_blob===closure.selected_definition&&!closure.nodes.some(n=>n.git_blob==="babc3348d95c38e983c948a7913ece850b6a7bda"));
 ck("closure","single unchanged e725 direct import",same([...u0Mask(source).matchAll(/^import\s+([^\n]+)$/gm)].map(m=>m[1].trim()),["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthDeparture"])&&closure.parent_source.git_blob===A.parent.source.git_blob&&closure.parent_peer===A.parent.independent_index);
 const inv=A.complete_inverse,pairs=[...inv.files,...inv.header_correspondences,inv.constructor_correspondence];let stages=0;
 ck("inverse","whole exact inverse identity",matches(JSON.stringify(inv,null,2)+"\n",A.complete_inverse_identity)&&A.complete_inverse_identity.git_blob==="bef315f7fb3fba48b30873ec652f3d4b78710001");
 ck("inverse","10 complete pairs /7 creations",pairs.length===10&&inv.files.length===7);
 for(const pair of pairs){
  ck("inverse",pair.label+" both full identities",matches(pair.before,pair.before_identity)&&matches(pair.after,pair.after_identity));
  let current=pair.before,forward=true;
  for(const s of pair.stages){forward=forward&&s.offset===0&&current===s.before;current=s.after;stages++;}
  ck("inverse",pair.label+" exact forward",forward&&current===pair.after);
  let reverse=true;for(const s of [...pair.stages].reverse()){reverse=reverse&&current===s.after;current=s.before;}
  ck("inverse",pair.label+" exact reverse",reverse&&current===pair.before);
 }
 ck("inverse","11 full stages /11 positions",stages===11&&inv.counts.stages===11&&inv.counts.positions===11);
 for(const x of inv.files)ck("inverse",x.role+" exact selected creation",x.before===""&&x.after===F[x.role].content);
 ck("inverse","parent/new full18 header correspondence",inv.header_correspondences[0].before===p.header&&inv.header_correspondences[0].after===d.header);
 ck("inverse","source/full18 audit correspondence",inv.header_correspondences[1].before===d.header&&inv.header_correspondences[1].after===a.header);
 ck("inverse","whole parent/current constructor correspondence",p.proof.includes(inv.constructor_correspondence.before)&&d.proof.includes(inv.constructor_correspondence.after)&&same(inv.constructor_correspondence.old_terms,pt.terms)&&same(inv.constructor_correspondence.new_terms,nt.terms));
 ck("inverse","no edits to inherited sources",inv.existing_source_edits===false&&inv.source_corrections.length===0);
 const clean=u0Mask(source);
 ck("source_flags","balanced comments and delimiters",!!u0Pairs(u0Tokens(source))&&!!u0Pairs(u0Tokens(audit)));
 ck("source_flags","fixed options only",same([...clean.matchAll(/^set_option\s+([^\n]+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]));
 ck("source_flags","no axiom/sorry/admit/native_decide/unsafe unsupported opening",!/^\s*axiom\b/m.test(clean)&&!/\b(?:sorry|admit|native_decide|unsafe|by_contra|norm_num)\b/.test(clean));
 ck("source_flags","no proof resource override",!/\b(?:maxHeartbeats|maxRecDepth|compiler\.extract_closed)\b/.test(clean));
 ck("source_flags","source requests axiom inspection for the complete endpoint",(source.match(/#print axioms /g)||[]).length===1&&source.includes("#print axioms "+d.name));
 ck("source_flags","imported audit applies the complete endpoint without claiming runtime axiom output",audit.includes(d.name)&&!audit.includes("#print axioms"));
 ck("qualification","source-only current parameters null",[api,closure,contract].every(x=>x.native_run===null&&x.runtime_base===null&&x.provider_carrier===null));
 ck("qualification","no new caller conditions or selected row",contract.caller_premises_added===0&&contract.boundaries.new_T110===false&&contract.boundaries.new_forward_row===false&&contract.guard==="The existing u17c = 0 implication only.");
 ck("qualification","all activity limits explicit false",Object.values(A.operations).every(x=>x===false)&&Object.values(contract.boundaries).every(x=>x===false));
 ck("qualification","scope exact18/107/122 and26/38",index.scope.old_constructor_terms===107&&index.scope.new_constructor_terms===122&&index.scope.new_physical_facts===15&&index.scope.source_nodes===26&&index.scope.source_edges===38&&index.endpoint.explicit_arguments===18);
 ck("qualification","reviewer inherited supplier authorship disclosed",I.reviewer_scope.authorship_disclosure.includes("did not author selected82091")&&I.reviewer_scope.authorship_disclosure.includes("earlier closure suppliers"));
 if(rows.some(r=>!r.pass))return{status:"FAIL_PRECHECK_SOURCE_REVIEW",checks:rows.length,failed:rows.filter(r=>!r.pass).length,rows,author_reproduction:"NOT_RUN"};
 const author=new Function(I.author_verifier_text+";return verifyOriginal88SixthOne;")()(A),expectedAuthor=JSON.parse(I.author_checks_text);
 ck("author_reproduction","exact740 once",same(author,expectedAuthor)&&author.checks===740&&author.failed.length===0&&author.native_executed===false);
 return {schema:"p196-original88-sixth-one-independent-checks-v1",status:rows.some(r=>!r.pass)?"FAIL_SOURCE_REVIEW":"PASS_INDEPENDENT_SOURCE_REVIEW_ONLY",checks:rows.length,groups:[...new Set(rows.map(r=>r.group))].length,failed:rows.filter(r=>!r.pass).length,source:"82091ca43fcf6ff6f4a08db3e18467c4bac57de7",full_audit:"e543161ad034c169141ddef2c90505058eed3bd9",author_reproduction:{checks:740,exact:true,runs:1},scope:{explicit_arguments:18,retained_witnesses:12,retained_facts:95,appended_physical_facts:15,parent_constructor_terms:107,new_constructor_terms:122,source_nodes:26,source_edges:38},inverse:{pairs:10,stages:11,positions:11,creations:7},native_executed:false,source_corrections:0,scalar_census:false,original_acquisitions:0,provider_calls:0,ref_changes:0,rows};
}
