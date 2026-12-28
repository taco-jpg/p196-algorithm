function review226227(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();
const P=new Function(I.parser+";return{decl,prop,spine,compact,outer,topAt,closeAt};")();
const C=[],F=[],math={};
function ok(v,id,detail){if(!v)throw Error("review assertion "+id+" "+JSON.stringify(detail));C.push({id,pass:true,...(detail===undefined?{}:{detail})});}
function hash(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function pinned(x,id){const p=hash(x.raw);ok(p.git_blob===x.pin.git_blob&&p.bytes===x.pin.bytes&&p.sha256===x.pin.sha256,id,p);return p;}
function block(s,name){const re=new RegExp("^(?:private )?theorem "+name+"\\b","m"),m=re.exec(s);if(!m)throw Error("missing block "+name);const tail=s.slice(m.index),next=tail.slice(1).search(/\n(?:private )?(?:theorem|def) |\n#print axioms |\nend /);return (next<0?tail:tail.slice(0,next+1)).trimEnd();}
function functionFacts(s){const out=[],re=/\bhave\s+([A-Za-z_][A-Za-z_0-9]*)\s*:(?!=)/g;let m;while((m=re.exec(s))){const tail=s.slice(re.lastIndex),n=P.topAt(tail,":=");if(n<0)throw Error("missing fact assignment "+m[1]);out.push({name:m[1],type:tail.slice(0,n).trim()});re.lastIndex+=n+2;}return out;}
function distinct(a){return [...new Set(a)];}
const targets={};
for(const t of I.targets){
 const x=t.source.raw,a=t.audit.raw;
 pinned(t.source,t.number+".source.pin");pinned(t.audit,t.number+".audit.pin");
 pinned(t.packet,t.number+".packet.pin");pinned(t.reproduction,t.number+".repro.pin");
 const d=P.decl(x,"theorem "+t.endpoint),ad=P.decl(a,"example");
 targets[t.number]={...t,d,ad};
 ok(d.names.length===t.arity,t.number+".arity",d.names);
 ok(P.compact(d.domain)===P.compact(ad.domain),t.number+".whole.audit.domain");
 ok(P.compact(d.result)===P.compact(ad.result),t.number+".whole.audit.conclusion");
 ok(P.compact(ad.body)==="byexact@"+t.module+"."+t.endpoint+d.names.join(""),t.number+".audit.complete.application");
 ok(a.includes("#print axioms "+t.module+"."+t.endpoint),t.number+".audit.axiom.target");
 ok(x.includes("set_option autoImplicit false")&&x.includes("set_option Elab.async false"),t.number+".explicit.configuration");
 ok(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(x),t.number+".no.placeholder.or.native");
 ok((x.match(/^theorem /gm)||[]).length===1,t.number+".one.public.endpoint");
 ok(x.includes("namespace "+t.module)&&x.includes("end "+t.module),t.number+".namespace.closure");
}
for(const [k,v]of Object.entries(I.donors))pinned(v,"donor."+k);
pinned(I.foundation,"Foundation.pin");
pinned(I.reuse.prior224225,"prior224225.reproduction.pin");
for(const [k,v]of Object.entries(I.source_ledgers))pinned(v,"source.ledger."+k);
const old=JSON.parse(I.reuse.prior224225.raw);
ok(old.metrics.checks===1336&&old.metrics.findings===22,"prior224225.authority");
ok(I.reuse.matched119.checks===119&&I.reuse.matched119.findings===15,"matchedOffset.authority");
const common=["ng_emission","ng_relation","low_bit","low_bounds","back_bit","back_bounds","growth_identity"];
for(const name of common)ok(block(targets[226].source.raw,name)===block(I.donors.primitive.raw,name),"226.helper.literal."+name);
for(const name of common.filter(x=>x!=="growth_identity"))ok(block(targets[227].source.raw,name)===block(I.donors.primitive.raw,name),"227.helper.literal."+name);
for(const name of ["back_equation","growth_identity","incoming_a_base"])ok(block(targets[227].source.raw,name)===block(I.donors.matchedOffset.raw,name),"227.offset.helper.literal."+name);
ok(block(targets[227].source.raw,"physical_matched_growing_offset")==="private "+block(I.donors.matchedOffset.raw,"physical_matched_growing_offset"),"227.whole.offset.copy.only.private");
ok(block(targets[227].source.raw,"four_nines_values")===block(I.donors.nines224.raw,"four_nines_values"),"227.four.nines.literal");
for(const n of ["carry_bounded","output_bounded","column_equation","back_column_equation","next_column_overflow_interior","folded_carry_transition"]){
 const b=block(I.foundation.raw,n);ok(b.includes("theorem "+n),"Foundation.public."+n,hash(b));
}
ok(I.foundation.raw.includes("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)"),"Foundation.reflected.index.definition");
const old225=P.decl(I.donors.following225.raw,"theorem three_growing_ten_nine_guard_forces_zero_back");
ok(old225.names.length===38,"226.parent38.arity");
const expect225="have hOld := P196.Direct196Nongrowth.ThreeGrowingTenNineFollowingGuard.three_growing_ten_nine_guard_forces_zero_back f a e d u r q s N i hf ha he hd hu hr hq ⟨hRoom.1,by omega⟩ hFGrow hAGrow hEGrow hDNG hUNG hRNG hQGrow hFA.1 hAE.1 hED.1 ⟨hDU.1,hDU.2.1⟩ ⟨hUR.1,hUR.2.1⟩ hRQ.1 hQS.1 hCurrent hLow hABack hPreviousQ hNextF hGuards.1";
const source226=targets[226].source.raw,source227=targets[227].source.raw;
ok(P.compact(source226).includes(P.compact(expect225)),"226.exact.parent38.application");
const oldResult=P.spine(P.prop(old225.result));
ok(P.compact(oldResult[0].raw)==="backCarryfN(i+1)=0"&&P.compact(oldResult[1].raw)==="backCarryfN(i+2)=0","226.parent.zero.projections");
ok(P.compact(targets[226].d.groups.find(g=>g.names.includes("hRoom")).type)==="0<i∧i+2<N","226.original.room");
ok(P.compact(targets[227].d.groups.find(g=>g.names.includes("hRoom")).type)==="0<i∧i<N","227.original.room");
ok(P.compact(targets[226].d.groups.find(g=>g.names.includes("hGuards")).type)==="si≠3∧s(i+1)≠8","226.both.guards");
ok(P.compact(targets[227].d.groups.find(g=>g.names.includes("hFExclusions")).type)==="fi≠4∧fi≠5","227.two.exclusions");
ok(source226.startsWith("import P196.Direct196Nongrowth.ThreeGrowingTenNineFollowingGuard\n"),"226.exact.import");
ok(source227.startsWith("import P196.Foundations.LychrelDigitSums\n"),"227.Foundation.only.import");
function affine(s){
 const ts=s.match(/[A-Za-z_]\w*|\d+|[()+*-]/g)||[];let at=0;
 const add=(a,b,sg=1)=>a.map((x,i)=>x+sg*b[i]),mul=(a,b)=>{if(a.slice(1).some(Boolean)&&b.slice(1).some(Boolean))throw Error("nonlinear index");if(!a.slice(1).some(Boolean))return b.map(x=>x*a[0]);return a.map(x=>x*b[0]);};
 function atom(){const t=ts[at++];if(t==="("){const a=sum();if(ts[at++]!==")")throw Error("index close");return a;}if(/^\d+$/.test(t))return[+t,0,0];if(t==="i")return[0,1,0];if(t==="N")return[0,0,1];throw Error("index atom "+t);}
 function term(){let a=atom();while(ts[at]==="*"){at++;a=mul(a,atom());}return a;}
 function sum(){let a=term();while(ts[at]==="+"||ts[at]==="-"){const o=ts[at++];a=add(a,term(),o==="+"?1:-1);}return a;}
 const a=sum();if(at!==ts.length)throw Error("index tail "+s);return a;
}
function proveRoom(idx,width,delta,strict){
 const a=affine(idx),b=affine(width),d=b.map((x,j)=>x-a[j]);if(strict)d[0]--;
 const c=[d[0]+d[1]+d[2]*(1+delta),d[1]+d[2],d[2]];
 return {holds:c.every(x=>x>=0),normalized:c,substitution:"i=1+h, N=i+"+delta+"+g; h,g≥0"};
}
function positive(idx){const a=affine(idx);return a[0]+a[1]-1>=0&&a[1]>=0&&a[2]>=0;}
for(const n of [226,227]){
 const raw=targets[n].d.body,delta=n===226?3:1,rows=[];
 const re=/\b(low_bit|back_bounds|growth_identity)\s+([a-z])\s+(\(N\+\d+\)|N)\s+(\(i(?:[+-]\d+)?\)|i)\s+/g;let m;
 while((m=re.exec(raw))){
  const idx=m[4],w=m[3],strict=m[1]!=="low_bit",r=proveRoom(idx,w,delta,strict);
  ok(r.holds,n+".room."+rows.length,{helper:m[1],row:m[2],index:idx,width:w,...r});
  if(m[1]==="growth_identity")ok(positive(idx),n+".positive."+rows.length,{index:idx});
  rows.push([m[1],m[2],w,idx]);
 }
 math["room"+n]=rows;
}
const indexFacts=functionFacts(targets[226].d.body).filter(x=>/Index$/.test(x.name));
for(const f of indexFacts){const [a,b]=f.type.split("=");ok(JSON.stringify(affine(a))===JSON.stringify(affine(b)),"226.symbolic."+f.name,{type:f.type,subtraction:"i≥1 supplies both natural predecessor identities"});}
function tokenize(s){const t=s.match(/[A-Za-z_][A-Za-z_0-9]*|\d+|[()[\],+\-*/=<>≤≥≠]/g)||[];const rest=s.replace(/[A-Za-z_][A-Za-z_0-9]*|\d+|[()[\],+\-*/=<>≤≥≠]|\s/g,"");if(rest)throw Error("unparsed atom "+rest+" in "+s);return t;}
const arities={carry:2,backCarry:3,output:2,nextColumns:3,f:1,a:1,e:1,d:1,u:1,r:1,q:1,s:1,m:1,k:1,j:1,c:1,b:1};
function expression(raw,E){
 const ts=tokenize(raw);let at=0;
 function atom(){const t=ts[at++];if(t==="("){const a=sum();if(ts[at++]!==")")throw Error("expr close "+raw);return a;}
  if(t==="["){const a=[];if(ts[at]!=="]"){a.push(sum());while(ts[at]===","){at++;a.push(sum());}}if(ts[at++]!=="]")throw Error("list close");return a;}
  if(/^\d+$/.test(t))return+t;
  if(t==="N")return E.N;if(t==="i")return E.i;
  if(arities[t]){const args=[];for(let j=0;j<arities[t];j++)args.push(atomArg(t,j));return E.call(t,args);}
  throw Error("unknown expr "+t+" in "+raw);
 }
 function atomArg(fn,j){if(["carry","backCarry","output","nextColumns"].includes(fn)&&j===0){const name=ts[at++];if(!E.rows[name])throw Error("row "+name);return name;}return atom();}
 function term(){let a=atom();while(["*","/"].includes(ts[at])){const o=ts[at++],b=atom();a=o==="*"?a*b:Math.floor(a/b);}return a;}
 function sum(){let a=term();while(ts[at]==="+"||ts[at]==="-"){const o=ts[at++],b=term();a=o==="+"?a+b:Math.max(0,a-b);}return a;}
 const value=sum();if(at!==ts.length)throw Error("expression tail "+ts.slice(at)+" in "+raw);return value;
}
function predicate(raw,E){
 const n=P.prop(raw);
 function go(x){if(x.kind==="and")return go(x.left)&&go(x.right);if(x.kind==="or")return go(x.left)||go(x.right);if(x.kind==="arrow")return!go(x.left)||go(x.right);if(x.kind!=="atom")throw Error("unsupported predicate "+x.kind);
  let s=P.outer(x.raw);if(s.startsWith("¬"))return!predicate(s.slice(1),E);
  for(const op of ["≠","≤","≥","=","<",">"]){const p=P.topAt(s,op);if(p>=0){const a=expression(s.slice(0,p),E),b=expression(s.slice(p+op.length),E);if(op==="=")return JSON.stringify(a)===JSON.stringify(b);if(op==="≠")return JSON.stringify(a)!==JSON.stringify(b);if(op==="≤")return a<=b;if(op==="≥")return a>=b;if(op==="<")return a<b;return a>b;}}
  throw Error("unknown predicate "+s);
 }return go(n);
}
function cellRow(v,l0,after,width){
 const row={v:Object.fromEntries(v.map((x,i)=>[i,x])),l:{0:l0},b:{[v.length]:after},o:{},width};
 for(let i=0;i<v.length;i++){row.o[i]=(v[i]+row.l[i])%10;row.l[i+1]=Math.floor((v[i]+row.l[i])/10);}
 for(let i=v.length-1;i>=0;i--)row.b[i]=Math.floor((v[i]+row.b[i+1])/10);
 if(v.some(x=>x<0||x>18)||Object.values(row.l).some(x=>x<0||x>1)||Object.values(row.b).some(x=>x<0||x>1))return null;
 return row;
}
const grow=(x,i)=>x.o[i]+x.v[i-1]+x.b[i]-10*x.b[i-1];
const nongrow=(x,i)=>x.o[i]+x.v[i]+x.b[i+1]-10*x.b[i];
function env(rows,N=100,i=7,mode=226){
 const E={rows,N,i};
 E.call=(name,args)=>{
  if(rows[name]){const v=rows[name].v[args[0]-i];if(v===undefined)throw Error("missing value "+name+" "+args[0]);return v;}
  const r=rows[args[0]],z=args[args.length-1]-i;
  if(name==="carry"){if(args[1]===r.width)return r.clock;const v=r.l[z];if(v===undefined)throw Error("missing low "+args);return v;}
  if(name==="backCarry"){if(args[1]!==r.width)throw Error("wrong reflected width "+args);const v=r.b[z];if(v===undefined)throw Error("missing reflected "+args);return v;}
  if(name==="output"){const v=r.o[z];if(v===undefined)throw Error("missing output "+args);return v;}
  if(name==="nextColumns"){if(args[1]!==r.width)throw Error("wrong next width");const target=(mode===226?{f:"a",a:"e",e:"d",d:"u",u:"r",r:"q",q:"s"}:{m:"k",k:"j",j:"c",c:"b",b:"f"})[args[0]];return E.call(target,[args[2]]);}
  throw Error("unknown function "+name);
 };return E;
}
const states226=[];
for(const z of [4,5])for(let bits=0;bits<1024;bits++){
 const b=Array.from({length:10},(_,i)=>(bits>>i)&1),[fl,fb,ab,el,eb,db,ub,rb,qb,ql]=b;
 const f=cellRow([10,9,z],fl,fb,100);if(!f||f.b[1]!==0||f.b[2]!==0)continue;
 const a=cellRow([9,grow(f,1),grow(f,2)],0,ab,101);if(!a||a.b[0]!==0)continue;
 const e=cellRow([18,grow(a,1),grow(a,2)],el,eb,102);if(!e)continue;
 const d=cellRow([12,grow(e,1),grow(e,2)],0,db,103);if(!d)continue;
 const u=cellRow([0,1,2].map(i=>nongrow(d,i)),1,ub,103);if(!u)continue;
 const r=cellRow([0,1,2].map(i=>nongrow(u,i)),1,rb,103);if(!r)continue;
 const q=cellRow([nongrow(r,0),nongrow(r,1)],Math.floor(ql/10),qb,103);if(!q)continue;
 q.v[-1]=0;q.l[-1]=ql;q.b[-1]=Math.floor(q.b[0]/10);
 const s={v:{0:grow(q,0),1:grow(q,1)},l:{},b:{},o:{},width:104};
 const rows={f,a,e,d,u,r,q,s};for(const [name,x]of Object.entries(rows))x.clock=["f","a","e","q"].includes(name)?1:0;
 const E=env(rows);states226.push({z,bits,rows,E});
}
ok(states226.length>0,"226.nonvacuous.local.overapproximation",states226.length);
const facts226=functionFacts(targets[226].d.body).filter(x=>x.name!=="hNot");
for(const f of facts226)ok(states226.every(s=>predicate(f.type,s.E)),"226.literal.fact."+f.name,{type:f.type,states:states226.length});
ok(states226.every(s=>s.rows.s.v[0]!==3&&s.rows.s.v[1]===8),"226.second.guard.contradiction",{states:states226.length});
ok(states226.every(s=>!predicate(targets[226].d.groups.find(g=>g.names.includes("hGuards")).type,s.E)),"226.no.full.input.with.F4.or.F5");
const summaries226={};
for(const s of states226){const key=String(s.z);(summaries226[key]??={states:0,S:new Set(),freeMasks:new Set()}).states++;summaries226[key].S.add(JSON.stringify([s.rows.s.v[0],s.rows.s.v[1]]));summaries226[key].freeMasks.add(s.bits);}
math.local226=Object.fromEntries(Object.entries(summaries226).map(([k,v])=>[k,{states:v.states,S:[...v.S],distinctBoundaryMasks:v.freeMasks.size}]));
math.local226.completeBoundaryCoordinates=["lowF_i","backF_i+3","backA_i+3","lowE_i","backE_i+3","backD_i+3","backU_i+3","backR_i+3","backQ_i+2","lowQ_i-1"];
math.local226.scalarFacts=facts226.length;
const paths227=[];
for(let k=0;k<=18;k++)for(let mask=0;mask<16;mask++){
 const backs=[0,0,1,1],low=[1,1,0,0],after=Array.from({length:4},(_,i)=>(mask>>i)&1),v=[k],ln=[];
 let valid=true;for(let n=0;n<4;n++){
  const x=v[n];if(x<0||x>18||Math.floor((x+after[n])/10)!==backs[n]){valid=false;break;}
  ln[n]=Math.floor((x+low[n])/10);
  v.push((x+low[n])%10+(x+after[n])%10);
 }
 if(!valid||v[4]>9||[4,5].includes(v[4]))continue;
 for(let prev=0;prev<2;prev++)for(let m=0;m<=18;m++)for(let aft=0;aft<2;aft++){
  const mb=Math.floor((m+aft)/10),ml=Math.floor((m+prev)/10),mo=(m+prev)%10;
  if(mo+3+mb-prev!==k)continue;
  const rows={m:{v:{[-1]:3+9*prev,0:m},l:{0:prev,1:ml},b:{[-1]:prev,0:mb,1:aft},o:{0:mo},width:100,clock:1}};
  for(let n=0;n<4;n++)rows[["k","j","c","b"][n]]={v:{0:v[n]},l:{0:low[n],1:ln[n]},b:{0:backs[n],1:after[n]},o:{0:(v[n]+low[n])%10},width:101,clock:0};
  rows.f={v:{0:v[4]},l:{},b:{},o:{},width:101};
  paths227.push({v,ln,after,prev,m,mb,ml,aft,rows,E:env(rows,100,7,227)});
 }
}
ok(paths227.length>0,"227.nonvacuous.local.paths",paths227.length);
ok(JSON.stringify(distinct(paths227.map(x=>x.v[0])).sort((a,b)=>a-b))===JSON.stringify([2,3,4,9]),"227.all.four.exits.retained");
ok(paths227.every(s=>predicate(targets[227].d.result,s.E)),"227.whole.source.result",{states:paths227.length});
ok(paths227.every(s=>predicate(targets[227].ad.result,s.E)),"227.whole.audit.result",{states:paths227.length});
const common227=targets[227].d.body.split("by_cases hKTwo :")[0];
for(const f of functionFacts(common227))ok(paths227.every(s=>predicate(f.type,s.E)),"227.common.fact."+f.name,{type:f.type,states:paths227.length});
const body227=targets[227].d.body;
const bTwo=body227.slice(body227.indexOf("· have hKN :"),body227.indexOf("· by_cases hKThree :"));
const bThree=body227.slice(body227.indexOf("· have hKN :",body227.indexOf("by_cases hKThree")),body227.indexOf("have hBits :"));
const bFour=body227.slice(body227.indexOf("· have hKN :",body227.indexOf("by_cases hKFour")),body227.indexOf("have hM := physical_matched_growing_offset"));
for(const [k,s]of[[2,bTwo],[3,bThree],[4,bFour]])for(const f of functionFacts(s)){const p=paths227.filter(x=>x.v[0]===k);ok(p.every(x=>predicate(f.type,x.E)),"227.branch"+k+".fact."+f.name,{type:f.type,states:p.length});}
const allFacts227=functionFacts(body227);
for(const name of ["hBits","hMPhase"]){const f=allFacts227.find(x=>x.name===name);ok(!!f&&paths227.filter(x=>x.v[0]===3).every(x=>predicate(f.type,x.E)),"227.branch3.complete."+name,{type:f?.type});}
for(const [value,offset]of [[4,1],[9,6]]){
 const s="physical_matched_growing_offset m N i 3 "+offset+" (backCarry m N (i-1)) hm hRoom hMGrow hPrevious hLowM rfl (hMK.trans "+(value===4?"hKFour":"hKNine")+") (by decide)";
 ok(P.compact(source227).includes(P.compact(s)),"227.exact.offset14.application."+value,{base:3,offset,freePreviousPhase:true});
}
ok(P.compact(source227).includes(P.compact("four_nines_values (k i) (j i) (c i) (b i) (f i) (carry k (i+1)) (carry j (i+1)) (carry c (i+1)) (carry b (i+1)) (backCarry k (N+1) (i+1)) (backCarry j (N+1) (i+1)) (backCarry c (N+1) (i+1)) (backCarry b (N+1) (i+1)) hLarge hAfterBit_k hAfterBit_j hAfterBit_c hAfterBit_b hKLow hJLow hCLow hBLow hKBack hJBack hCBack hBBack hKJBalance hJCBalance hCBBalance hBFBalance")),"227.exact.reused.nine.helper.application");
math.local227={states:paths227.length,distinctKJCBFAndAfter:distinct(paths227.map(x=>JSON.stringify([x.v,x.ln,x.after]))).length,
 perK:Object.fromEntries([2,3,4,9].map(k=>{const p=paths227.filter(x=>x.v[0]===k);return[k,{states:p.length,m:distinct(p.map(x=>x.m)).sort((a,b)=>a-b),previousM:distinct(p.map(x=>3+9*x.prev)).sort((a,b)=>a-b),reflectedMAfter:distinct(p.map(x=>x.aft)).sort()}];})),
 completePaths:paths227.map(({E,rows,...x})=>x)};
ok(math.local227.perK[3].m.join(",")==="0,9","227.zero.wrap.phase.retained");
ok(math.local227.perK[4].m.join(",")==="1,10","227.offset.one.both.wraps");
ok(math.local227.perK[9].m.join(",")==="6,15","227.offset.six.both.wraps");
ok(math.local227.perK[3].reflectedMAfter.join(",")==="0,1","227.M.after.free.when.permitted");
F.push(
 {id:"status",text:"Independent source/API/arithmetic review only. No Lean elaboration, strict linter, native object or actual196 realization is asserted."},
 {id:"authority",text:"Reuses exact 224/225 independent1336+22 and matched-offset119+15; no author builder, old arithmetic suite or historical classifier executed."},
 {id:"226-domain",text:"All38 explicit arguments and the entire literal audit are retained. The second guard and stronger i+2<N room are material."},
 {id:"226-parent",text:"The old38 endpoint is called with the exact first-column map projections; it supplies reflectedF at i+1 and i+2 equal to zero."},
 {id:"226-growth",text:"Seven growing identities use the SAME row at the SAME width. The predecessor indices are normalized before omega; every required positive/interior index follows symbolically from room."},
 {id:"226-ng",text:"Eight nongrowing equations retain the actual current low and reflected-after carries. No small coefficient is used to assign a NEXT reflected bit."},
 {id:"226-contradiction",text:"For F_(i+2)=4 or5, complete finite local boundary overapproximation yields A=(9,0,14/15), E=(18,9,5/6), D=(12,8,15/16), U_i=4,U_(i+1)=18, R_i=10,R_(i+1)=17,Q=(2,15), S_(i+1)=8."},
 {id:"226-free",text:"Every binary boundary in the independent local calculation is explicit; no width sampling, full symmetric realization or fixed tail is assumed."},
 {id:"227-domain",text:"All30 explicit arguments and every conjunction/disjunction of the full audit are checked. No admissibility of f or extra next-column room is silently introduced."},
 {id:"227-lower",text:"Growing M balance with previous3/12 and the same incoming carry gives K>=2. Nongrowing K reflected0 gives K<=9."},
 {id:"227-two",text:"K2 retains the exceptional M9 wrap with previousM12, current reflected0, next low1, next reflected0."},
 {id:"227-three",text:"K3 retains its affine four reflected-bit formula and both M0/M9 alternatives. The full F<=9 and F!=4/5 restriction is evaluated without fixing additional reflected bits."},
 {id:"227-four",text:"K4 remains present and uses the exact copied matched-offset result with base3, offset1."},
 {id:"227-nine",text:"K>=5 reduces to K9 through the literal reviewed four_nines_values helper; the matched offset is base3, offset6."},
 {id:"helpers",text:"All primitive bodies, the three matched-offset helpers, the complete private matched-offset copy and four_nines_values are byte-checked against their pinned donors."},
 {id:"canonical-scope",text:"The actual24 attachment is outside this supplier review. Its separately frozen SAME-row transport and room derivations are not promoted here."},
 {id:"boundary",text:"226 has room i+2<Fwidth; 227 has i<Mwidth. These distinct widths are not conflated."},
 {id:"new-computation",text:"Only independent finite local scalar balances were evaluated. The author's saved32/11/57 DATA and all old producers were not executed."}
);
return {schema:"p196-independent-226-227-review-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
 metrics:{checks:C.length,findings:F.length,endpoints:2,arguments:68,local226States:states226.length,local227States:paths227.length},
 sources:I.targets.map(t=>({number:t.number,module:t.module,endpoint:t.endpoint,source:t.source.pin,audit:t.audit.pin})),
 reuse:{prior224225:I.reuse.prior224225.pin,matched119:I.reuse.matched119},
 checks:C,findings:F,mathematics:math,
 exclusions:I.context,qualification:"These checks do not replace Lean kernel/native validation. No source, public API or audit was changed."};
}
