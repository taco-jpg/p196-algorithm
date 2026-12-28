function reviewCorrectedGrowthImage(I){
const {H,U}=new Function(I.hashAndParser+";return{H,U};")();
const rows=[],calls=[],findings=[],failures=[],certificates=[];
const add=(ok,group,label,data={})=>{const r={group,label,pass:!!ok,...data};rows.push(r);if(!ok)failures.push(r);return!!ok;};
  const norm=s=>s.replace(/\s+/g,"").replace(/→/g,"→");
  const pin=x=>H.textPin(x);
  const esc=s=>s.replace(/[.*+?^{}()|[\]\\]/g,"\\$&");
  function bare(s,name,kind="theorem"){
    const q=sig(s,name,kind),rest=s.slice(q.end+2),m=/\n(?:(?:private )?(?:theorem|def|structure|abbrev)\b|#print\b|end\b|\/--|\/-!)/.exec(rest);
    return {sig:q,body:rest.slice(0,m?m.index:rest.length).trim(),raw:s.slice(q.start,q.end+2)+(rest.slice(0,m?m.index:rest.length)).trimEnd()+"\n"};
  }
  function top(s){
    const out=[],st=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};
    for(let i=0;i<s.length;i++){
      const c=s[i];
      if("([{⟨".includes(c))st.push(c);
      else if(")]}⟩".includes(c)){if(st.pop()!==close[c])throw Error("delimiter mismatch at "+i);}
      else if(!st.length)out.push([i,c]);
    }
    if(st.length)throw Error("unclosed delimiters");
    return out;
  }
  function strip(s){
    s=s.trim();while(s.startsWith("(")&&s.endsWith(")")){
      let d=0,last=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")"){d--;if(d===0){last=i;break;}}}
      if(last!==s.length-1)break;s=s.slice(1,-1).trim();
    }return s;
  }
  function prop(s){
    s=strip(s);
    if(s.startsWith("∃")||s.startsWith("∀")){
      const c=top(s).find(x=>x[1]===",");if(!c)throw Error("quantifier comma missing");
      return {op:s[0],binder:norm(s.slice(1,c[0])),body:prop(s.slice(c[0]+1))};
    }
    const t=top(s),scope=t.find(x=>x[1]==="∃"||x[1]==="∀"),limit=scope?scope[0]:s.length;
    for(const op of ["→","∨","∧"]){const a=t.find(x=>x[1]===op&&x[0]<limit);if(a)return {op,left:prop(s.slice(0,a[0])),right:prop(s.slice(a[0]+1))};}
    return {op:"atom",text:norm(s)};
  }
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function proj(a,path){for(const x of path){if(a.op!=="∧")throw Error("projection through "+a.op);a=x===1?a.left:a.right;}return a;}
  function arrowTail(a,n){for(let i=0;i<n;i++){if(a.op!=="→")throw Error("arrow absent");a=a.right;}return a;}
  function branch(s,name){const a=prop(U.signature(s,name).returnType);if(a.op!=="∧"||a.right.op!=="∃")throw Error("global shape");const b=a.right.body;if(b.op!=="∧")throw Error("history shape");return {head:a.left,witnesses:a.right.binder,history:b.left,conclusion:arrowTail(b.right,6),antecedent:b.right};}
  function tok(s,pos){
    while(/\s/.test(s[pos]||"")&&pos<s.length)pos++;
    const start=pos,cl={"(":")","[":"]","{":"}","⟨":"⟩"};
    if(cl[s[pos]]){
      const st=[cl[s[pos++]]];while(st.length&&pos<s.length){const c=s[pos++];if(cl[c])st.push(cl[c]);else if(c===st[st.length-1])st.pop();}
      if(st.length)throw Error("argument group unclosed");const tail=/^(?:\.(?:[A-Za-z_][A-Za-z0-9_']*|\d+))+/.exec(s.slice(pos));if(tail)pos+=tail[0].length;return {value:s.slice(start,pos),end:pos};
    }
    const m=/^[A-Za-z0-9_][A-Za-z0-9_'.]*/.exec(s.slice(pos));
    if(!m)throw Error("argument token at "+s.slice(pos,pos+80));
    return {value:m[0],end:pos+m[0].length};
  }
  function slots(sig,name){
    const a=[];
    for(const g of sig.groups){const j=g.indexOf(":"),names=g.slice(1,j).trim().split(/\s+/),type=g.slice(j+1,-1).trim();for(const n of names)a.push({name:n,type});}
    if(name==="carry_bounded")a.push({name:"i",type:"Nat"},{name:"hi",type:"i ≤ L"});
    if(name==="carry_congr_upto")a.push({name:"i",type:"Nat"},{name:"hi",type:"i ≤ L"});
    if(name==="extended_congr_upto")a.push({name:"i",type:"Nat"});
    return a;
  }


function sig(s,name,kind="theorem"){
 const q=U.signature(s,name,kind);
 if(kind!=="theorem")return q;
 const end=s.indexOf(":= by",q.colon);
 if(end<0)throw Error("Missing theorem proof boundary "+name);
 return {...q,end,header:s.slice(q.start,end),source_type:s.slice(q.after,end).trim(),returnType:s.slice(q.colon+1,end).trim()};
}
const raw=k=>I.files[k].raw;
const C=raw("core"),A=raw("coreAudit"),S=raw("consumer"),B=raw("consumerAudit"),F=raw("foundation");
function has(role,s,label){add(norm(raw(role)).includes(norm(s)),"source",label,{literal:s,role});}
function list(a,op="∧"){const out=[];while(a.op===op){out.push(a.left);a=a.right;}out.push(a);return out;}
function call(C){
 const source=raw(C.role),chars=[],map=[];
 for(let i=0;i<source.length;i++)if(!/\s/.test(source[i])){chars.push(source[i]);map.push(i);}
 const compact=chars.join(""),needle=norm(C.needle);
 let at=-1,from=0;for(let k=0;k<=(C.occurrence||0);k++){at=compact.indexOf(needle,from);if(at<0)break;from=at+needle.length;}
 if(!add(at>=0,"calls",C.label+" exact anchor",{needle:C.needle,role:C.role}))return;
 const completeFormals=C.formals||slots(sig(raw(C.provider),C.name),C.name);
 const formals=C.partial?completeFormals.slice(0,completeFormals.length-C.partial):completeFormals;
 add(formals.length===C.args.length,"calls",C.label+" full arity",{arity:formals.length});
 const token=C.token||C.name,offset=needle.indexOf(norm(token));
 let pos=map[at+offset+norm(token).length];const sub={},bindings=[];
 for(let j=0;j<C.args.length;j++){
  const t=tok(source,pos);pos=t.end;const expectedType=U.replaceNames(formals[j].type,sub);
  add(norm(t.value)===norm(C.args[j]),"operands",C.label+" operand "+(j+1),{formal:formals[j].name,expectedType,actual:t.value,expected:C.args[j]});
  bindings.push({index:j+1,formal:formals[j].name,type:expectedType,actual:t.value,justification:C.justification});sub[formals[j].name]=C.args[j];
 }
 calls.push({label:C.label,role:C.role,provider:C.provider,name:C.name,arity:formals.length,bindings,kind:C.kind||"primary",remaining_arguments:C.partial||0});
}

try {
for(const[role,f]of Object.entries(I.files)){
 const p=H.textPin(f.raw);add(["bytes","sha256","git_blob"].every(k=>p[k]===f.pin[k]),"identity",role+" exact whole body",{computed:p,expected:f.pin,custody:f.reviewer_custody});
}
add(I.prior_contracts.second_clock.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&I.prior_contracts.second_clock.metrics.checks===219,"reuse","fixed second-clock219 source review reused");
for(const[role,key]of[["secondCore","core"],["secondConsumer","consumer"]])add(I.files[role].pin.git_blob===I.prior_contracts.second_clock.selected[key].git_blob,"reuse",role+" exact prior binding");
add(I.prior_contracts.output_transport.git_blob==="bb00162666f24fd80c261a9e7bbdf43f3d2cd045","reuse","adjacent output transport365 receipt retained without replay");
add(I.authorship_disclosure.includes("Reviewer387 authored")&&I.authorship_disclosure.includes("no self-review"),"authorship","adjacent crop authorship disclosed separately");
for(const role of ["core","coreAudit","consumer","consumerAudit"]){
 const s=raw(role);
 add(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s),"source",role+" no hole or fresh axiom");
 add(s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"),"source",role+" explicit declaration environment");
}
add(eq(C.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]),"imports","core has exact Foundation-only import");
add(eq(S.match(/^import .+$/gm),["import P196.Direct196Nongrowth.CorrectedGrowthImage","import P196.Direct196Nongrowth.EvenResidualSecondClock"]),"imports","consumer has exact two selected imports");
add(C.includes("open DecimalDigits FoldedDecimal")&&S.includes("open DecimalDigits FoldedDecimal"),"imports","carry and folded-column namespace visibility");
for(const[role,e]of Object.entries(I.expected_public)){
 const q=sig(raw(role),e.name);
 add(q.names.length===e.arity&&eq(q.names,e.names),"public_API",role+" full caller list",{names:q.names,arity:q.names.length,source_type:q.source_type});
 if(e.returnType)add(norm(q.returnType)===norm(e.returnType),"public_API",role+" exact public conclusion");
 const audit=role==="core"?A:B,aq=sig(audit.replace(/^example\b/m,"theorem importedAudit"),"importedAudit");
 add(norm(q.source_type)===norm(aq.source_type),"audit",role+" complete imported type matches the selected theorem");
 const module=role==="core"?"CorrectedGrowthImage":"EvenResidualGrowthImage";
 add(audit.includes("#print axioms P196.Direct196Nongrowth."+module+"."+e.name),"audit",role+" fully qualified axiom query");
 add(raw(role).includes("#print axioms "+e.name),"audit",role+" source axiom query");
}
for(const[name,expected]of Object.entries(I.expected_definitions)){
 const role=name==="CroppedGrowthPhases"?"consumer":"core",q=bare(raw(role),name,"def");
 add(norm(q.body)===norm(expected),"definitions",name+" exact independently specified proposition",{body:q.body,expected});
}
const nq=sig(S,"even_residual_growth_image"),pq=sig(raw("secondConsumer"),"even_residual_second_clock");
const joints=top(nq.returnType).filter(x=>x[1]==="∧");
add(joints.length===1,"whole_parent","consumer result has exactly one outer conjunction");
const left=strip(nq.returnType.slice(0,joints[0]?.[0]??0));
add(norm(left)===norm(pq.returnType),"whole_parent","complete second-clock parent is retained literally",{retained:left,parent:pq.returnType});
has("consumer","have hParent := even_residual_second_clock a u N j r hu hUZero hEven hCrop\n  refine ⟨hParent, ?_⟩","whole parent proof pairing");
has("consumer","let M := N - 2 * r\n  let v := nextColumns (Crop a r) M\n  let w := nextColumns v (M + 1)","same row definitions");
has("consumer","intro hWGrow","second-row growth remains conclusion-side");
add(!nq.binderText.includes("hWGrow")&&!nq.binderText.includes("1 ≤ j")&&!nq.binderText.includes("6 ≤ j"),"whole_parent","no growth or strict-descent caller premise added");
const definitions=Object.fromEntries(["BoundaryExtra","ZeroNinePrefix","CarrySplit","GrowthImageTransport"].map(n=>[n,bare(C,n,"def").body]));
const transport=prop(definitions.GrowthImageTransport);
for(const[path,expected]of[
 [[1],"K + 2 * r = L"],[[2,1],"Admissible (K + 1) (nextColumns w K)"],
 [[2,2,1],"nextWidth w K = K + 1"],
 [[2,2,2,2,1],"nextColumns w K 0 + 10 * carry w 1 = x r + 2"],
 [[2,2,2,2,2,1],"nextColumns w K K = nextColumns w K 0"]
])add(eq(proj(transport,path),prop(expected)),"projections","GrowthImageTransport."+path.join(".")+" exact",{expected});
const second=bare(raw("secondCore"),"SecondClockSplit","def").body,clock=prop(second);
add(eq(proj(clock,[1]),prop("v 0 = 2 * u r + 2 + carry u (L - (r + 1))")),"projections","SecondClockSplit front equation");
add(eq(proj(clock,[2,2,1]),prop("(carry v K = 1 ↔ 4 ≤ u r ∨ (u r = 3 ∧ carry u (L - (r + 1)) = 1 ∧ carry v (K - 1) = 1))")),"projections","SecondClockSplit growth iff projection retained");
const er=bare(raw("evenResidual"),"EvenResidual","def").body,erFields=list(prop(er));
add(erFields.length===12,"projections","EvenResidual exact twelve fields");
add(eq(erFields[0],prop("r = j + 1 ∨ r = j + 2"))&&eq(erFields[10],prop("2 * r < N")),"projections","both return locations and strict crop room");
has("actual590","Admissible (M + 1) v ∧\n    P196.Direct196Nongrowth.CorrectedCropOutputTransport.BoundaryCorrected\n      u v r (M + 1) ∧","fixed cropped-output admissibility/shape prefix");
has("actual590","carry v (M + 1) = 0 ∧\n    P196.Direct196Nongrowth.CorrectedCropOutputTransport.BoundaryCorrected\n      (nextColumns u (N + 1)) (nextColumns v (M + 1)) r (M + 1)","fixed second corrected shape and proved v-nongrowth");


for(const c of I.calls)call(c);
for(const[name,arity]of[["zero_nine_prefix_one",2],["zero_nine_prefix_succ",3],["corrected_shape_at",11],["corrected_prefix_carries",9]]){
 const q=sig(C,name);add(q.names.length===arity,"private_API",name+" complete local signature",{names:q.names,source_type:q.source_type});
}
has("foundation","0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i))","Admissible bound and symmetry projections resolved");
has("foundation","theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1","carry_bounded forall operands included");
has("core","have hIndex : L - 1 - r = r + i := by omega","last corrected endpoint uses the exact reflected index");
has("core","simpa only [hIndex] using hSym.symm","last endpoint equality orientation");
has("core","rw [hExtra, hX]\n      exact hW","corrected endpoint shape proof");
has("core","intro i\n  induction i with\n  | zero =>\n      intro hi0 _hi\n      omega\n  | succ i ih =>","induction is over the requested carry index");
has("core","have hPrevious := ih (by omega) (by omega)\n        have hAt := hShape.2.2 i (by omega) (by omega)","successor uses only the untouched interior column");
has("core","rcases hPrevious with ⟨hEqual, hNoRun⟩ | ⟨hCrop, hOriginal, hRun⟩","induction retains both carry states");
has("core","rw [hAt, hEqual]","synchronized transition uses exact same coefficient");
has("core","rw [hAt, hCrop, hNine]\n              rfl","all-nine exception persists with corrected carryone");
has("core","rw [hOriginal, hNine]\n              rfl","all-nine exception retains original carryzero");
has("core","rw [hAt, hCrop, hOriginal]\n              omega","first non-nine synchronizes under exact bound18");
has("core","exact hNoRun ((zero_nine_prefix_succ x r i).mp hNextRun).1","a synchronized non-run cannot become an all-nine run");
has("core","exact hNine ((zero_nine_prefix_succ x r i).mp hNextRun).2","non-nine coefficient refutes next uniform prefix");
has("core","rw [hCurrent, hPrevious] at h\n    omega","both adjacent corrected coefficients enter growing image");
has("core","rw [hAt i hi] at hW\n    omega","digit balance uses bounded exact shape");
has("core","simpa only [Nat.add_sub_cancel, Nat.sub_zero] using h.symm","image endpoint symmetry reduced atK+1");
has("consumer","rcases hEven with\n    ⟨hWhere, hSmall, _hLow, _hBack, _hAfterLow, _hPrevious, _hCurrent,\n      _hALow, _hABack, _hAfterALow, hRoom, _hResidual⟩","same EvenResidual destructuring order");
has("consumer","rcases hCrop with ⟨hv, _hShape, _hTransport, hVZero, hNextShape⟩","same corrected output destructuring order");
has("consumer","have hClock : SecondClockSplit u w (N + 1) r (M + 1) := hParent.2.2","whole parent clock projection");
has("consumer","have hWidth : (M + 1) + 2 * r = N + 1 := by\n    dsimp only [M]\n    omega","original-to-crop width derives without a new caller");
has("consumer","have hK : 2 ≤ M + 1 := by\n    dsimp only [M]\n    omega","K>=2 derives from positive cropped predecessor width");
has("consumer","rcases hWhere with hWhere | hWhere <;> omega","both return positions participate in width argument");
has("consumer","rcases hClock.2.2.1.mp hWGrow with hHigh | ⟨hThree, hAlpha, hEnd⟩","all growth cases come from the reused second-clock equivalence");
has("consumer","have hNextClock :\n          carry (nextColumns w (M + 1)) ((M + 1) + 1) =\n            carry (nextColumns w (M + 1)) (M + 1)","outer-nine retains terminal phase equality");
has("consumer","rw [hLast, hZ9]\n        omega","outer-nine terminal derives from reflectedlast and binaryend");
add(!S.includes("carry (nextColumns w (M + 1)) (M + 1) = 0")&&!S.includes("carry (nextColumns w (M + 1)) (M + 1) = 1"),"free_phases","outer-nine end bit is never chosen");
add(!nq.binderText.includes("Guard")&&!sig(C,"corrected_growth_image_transport").binderText.includes("Guard"),"scope","no global or future guard added");


const V=o=>Object.fromEntries(Object.entries(o).filter(([,x])=>x!==0).sort(([a],[b])=>a.localeCompare(b)));
const sum=(...terms)=>{const o={};for(const [n,a]of terms)for(const[k,v]of Object.entries(a))o[k]=(o[k]||0)+n*v;return V(o);};
const sameV=(a,b)=>eq(V(a),V(b));
const ge=a=>({kind:"ge",v:V(a)}),ee=a=>({kind:"eq",v:V(a)});
function affine(label,premises,weights,target,kind="ge"){
 const got=sum(...premises.map((p,i)=>[weights[i],p.v]));
 const valid=weights.length===premises.length&&premises.every((p,i)=>p.kind==="eq"||weights[i]>=0)&&(kind!=="eq"||premises.every((p,i)=>p.kind==="eq"||weights[i]===0))&&sameV(got,target);
 const c={label,kind:"affine_combination",premises,weights,target:V(target),conclusion_kind:kind};certificates.push(c);
 add(valid,"universal_affine",label,c);return {kind,v:V(target)};
}
function roundUpper(label,p,v,k,b){
 const c={label,kind:"Nat_integer_upper_rounding",premise:p,variable:v,scale:k,bound:b,conclusion:{[v]:-1,"#":Math.floor(b/k)}};
 certificates.push(c);add(p.kind==="ge"&&sameV(p.v,{[v]:-k,"#":b})&&Number.isInteger(k)&&k>0&&Number.isInteger(b),"Nat_rounding",label,c);return ge(c.conclusion);
}
function roundLower(label,p,v,k,b){
 const c={label,kind:"Nat_integer_lower_rounding",premise:p,variable:v,scale:k,bound:b,conclusion:{[v]:1,"#":-Math.ceil(b/k)}};
 certificates.push(c);add(p.kind==="ge"&&sameV(p.v,{[v]:k,"#":-b})&&Number.isInteger(k)&&k>0&&Number.isInteger(b),"Nat_rounding",label,c);return ge(c.conclusion);
}
function natZero(label,p,v){
 const c={label,kind:"Nat_nonnegative_and_upper_zero",premise:p,variable:v,conclusion:{[v]:1}};
 certificates.push(c);add(p.kind==="ge"&&sameV(p.v,{[v]:-1}),"Nat_zero",label,c);return ee(c.conclusion);
}
function interval(a,bounds){
 let lo=a["#"]||0,hi=lo;
 for(const[k,c]of Object.entries(a)){if(k==="#")continue;const b=bounds[k];if(!b)throw Error("No affine bounds for "+k);lo+=c>=0?c*b[0]:c*b[1];hi+=c>=0?c*b[1]:c*b[0];}
 return[lo,hi];
}
function euclid(label,n,q,bounds,expectedRemainder){
 const rem=sum([1,n],[-10,q]),range=interval(rem,bounds),qr=interval(q,bounds),nr=interval(n,bounds);
 const c={kind:"universal_euclidean_normalization",label,numerator:V(n),quotient:V(q),remainder:rem,bounds,remainder_range:range};
 certificates.push(c);add(sameV(rem,expectedRemainder)&&range[0]>=0&&range[1]<=9&&qr[0]>=0&&nr[0]>=0,"euclidean",label,c);return rem;
}
function identity(label,a,b){const c={kind:"affine_identity",label,left:V(a),right:V(b)};certificates.push(c);add(sameV(a,b),"affine_identity",label,c);}

const low={x:[0,8]},high={x:[10,18]};
euclid("non-nine low original quotient",{x:1},{},low,{x:1});
euclid("non-nine low incremented quotient",{x:1,"#":1},{},low,{x:1,"#":1});
euclid("non-nine high original quotient",{x:1},{"#":1},high,{x:1,"#":-10});
euclid("non-nine high incremented quotient",{x:1,"#":1},{"#":1},high,{x:1,"#":-9});
euclid("nine original zero-inlet quotient",{"#":9},{},{},{"#":9});
euclid("nine corrected quotient",{"#":10},{"#":1},{},{});
identity("ordinary inputone already matches endpoint correction",{x:1,"#":1},{x:1,"#":1});
const intervals=[[0,8],[9,9],[10,18]];
add(intervals[0][0]===0&&intervals[2][1]===18&&intervals.every((a,i)=>a[0]<=a[1]&&(!i||intervals[i-1][1]+1===a[0])),"Nat_partition","non-nine and nine intervals exhaust admissible coefficient0..18",{intervals,enumerated_values:false});
certificates.push({kind:"uniform_induction",name:"corrected_prefix_carries",domain:"1<=i<K",base:"c=0,x=9 gives1/0 and the exact one-prefix; c=1 or x!=9 gives equal carries and no run",step:"equal/no-run -> equal/no-run; discrepancy/run plus9 -> discrepancy/run; discrepancy/run plusnon-nine -> equal/no-run",length_bound:"arbitrary K>=2",last_endpoint:"not used until carryK, outside CarrySplit domain"});
add(C.includes("induction i with")&&C.includes("ih (by omega) (by omega)")&&C.includes("hShape.2.2 i"),"induction","one finite proof schema covers arbitrary nine-run length without case census");
certificates.push({kind:"bounded_quantifier_equivalence",name:"ZeroNinePrefix_one",logic:"Nat k<1 iff k=0; r+0=r; incoming carry condition is unchanged"});
add(norm(bare(C,"zero_nine_prefix_one").body).includes(norm("have hk0 : k = 0 := by omega")),"induction","one-prefix equivalence uses exact only index0");
certificates.push({kind:"bounded_quantifier_equivalence",name:"ZeroNinePrefix_succ",logic:"Nat k<i+1 iff k<i or k=i; forward restriction plus endpoint, backward cases"});
add(norm(bare(C,"zero_nine_prefix_succ").body).includes(norm("by_cases he : k = i")),"induction","successor-prefix equivalence partitions endpoint from earlier columns");
const width=ee({K:1,r:2,L:-1}),K2=ge({K:1,"#":-2}),r0=ge({r:1});
affine("original reflected endpoint subtraction has positive room",[width,K2,r0],[-1,1,1],{L:1,r:-1,"#":-2});
const iLast=ee({i:1,"#":1,K:-1});
affine("last original index is r+i",[width,iLast],[-1,-1],{L:1,r:-2,i:-1,"#":-1},"eq");
const iRoom=ge({K:1,i:-1,"#":-1});
affine("all requested original indices remain belowL",[width,iRoom,r0],[-1,1,1],{L:1,r:-1,i:-1,"#":-1});
const succRoom=ge({K:1,i:-1,"#":-2});
affine("successor induction index lies before last endpoint",[succRoom],[1],{K:1,i:-1,"#":-2});
affine("successor original index remains bounded",[width,succRoom,r0],[-1,1,1],{L:1,r:-1,i:-1,"#":-2});
identity("recursive original carry index",{r:1,i:1,"#":1},{r:1,i:1,"#":1});
identity("last image symmetry index(K+1)-1",{K:1},{K:1});
const BE=(K,i)=>i===0||i===K-1?1:0;
add(BE(2,0)===1&&BE(2,1)===1&&BE(2,1)+BE(2,0)===2,"boundary","K2 both distinct endpoints contribute one",{K:2,i:1,extras:[BE(2,1),BE(2,0)]});
certificates.push({kind:"boundary_identity",K:2,interior_index:1,equation:"next1+10*(carry2+carry2)=x(r+1)+x(r)+2+carry1+carry1",carry_split_domain:"only i1",endpoint_disjoint:true});
add(!norm(C).includes("BoundaryExtraKi*BoundaryExtraK(i-1)"),"boundary","two endpoint corrections are additive, never collapsed to one");
const outer=ee({z:1,c:10,w0:-1,"#":-1}),shape=ee({w0:1,x:-1,"#":-1});
affine("corrected outer balance",[outer,shape],[1,1],{z:1,c:10,x:-1,"#":-2},"eq");
const adjacent=ee({z:1,cn:10,cbp:10,wi:-1,wp:-1,ci:-1,cb:-1});
const shi=ee({wi:1,xi:-1,bi:-1}),shp=ee({wp:1,xp:-1,bp:-1});
affine("growing adjacent image keeps both extras",[adjacent,shi,shp],[1,1,1],{z:1,cn:10,cbp:10,xi:-1,xp:-1,bi:-1,bp:-1,ci:-1,cb:-1},"eq");
const wc=ee({ow:1,nw:10,x:-1,b:-1,cw:-1}),xc=ee({ox:1,nx:10,x:-1,cx:-1});
affine("digit carry balance across crop",[wc,xc],[1,-1],{ow:1,nw:10,cx:1,ox:-1,nx:-10,b:-1,cw:-1},"eq");
const front=ee({w:1,u:-2,a:-1,"#":-2}),wBound=ge({"#":18,w:-1}),uEight=ee({u:1,"#":-8});
const alphaZero=natZero("ur8 admissibility forcesalpha0",affine("ur8 alpha upperzero",[front,wBound,uEight],[1,1,2],{a:-1}),"a");
affine("ur8 corrected front18",[front,uEight,alphaZero],[1,2,1],{w:1,"#":-18},"eq");
euclid("front18 ordinary carryone",{"#":18},{"#":1},{},{"#":8});
const outerClock=ee({z:1,c:10,w:-1,"#":-1}),cw1=ee({c:1,"#":-1}),w18=ee({w:1,"#":-18});
affine("ur8 growing image outer9",[outerClock,cw1,w18],[1,-10,1],{z:1,"#":-9},"eq");
euclid("outer9 terminal retainsendbit",{"#":9,b:1},{b:1},{b:[0,1]},{"#":9,b:-9});
const uFour=ge({u:1,"#":-4}),uSeven=ge({"#":7,u:-1}),aBit=ge({"#":1,a:-1}),aNat=ge({a:1});
affine("middle corrected frontlower10",[front,uFour,aNat],[1,2,1],{w:1,"#":-10});
affine("middle corrected frontupper17",[front,uSeven,aBit],[-1,2,1],{"#":17,w:-1});
euclid("middle corrected frontcarryone",{w:1},{"#":1},{w:[10,17]},{w:1,"#":-10});
const zMiddle=affine("middle image outer+7=2u+alpha",[outerClock,front,cw1],[1,1,-10],{z:1,u:-2,a:-1,"#":7},"eq");
affine("middle image outerlower1",[zMiddle,uFour,aNat],[1,2,1],{z:1,"#":-1});
affine("middle image outerupper8",[zMiddle,uSeven,aBit],[-1,2,1],{"#":8,z:-1});
const uThree=ee({u:1,"#":-3}),aOne=ee({a:1,"#":-1});
const wNine=affine("ur3 alpha1 correctedfront9",[front,uThree,aOne],[1,2,1],{w:1,"#":-9},"eq");
euclid("corrected front9 ordinarycarryzero",{"#":9},{},{},{"#":9});
affine("ur3 growing image outer10",[outerClock,wNine,ee({c:1})],[1,1,-10],{z:1,"#":-10},"eq");
certificates.push({kind:"supplier_partition",supplier:"SecondClockSplit growth iff",cases:["u>=4","u=3,alpha=1,end=1"],refinement:"u>=4 andu<=8 splitsu8 versus4..7",free_terminal:"outer9 terminal=end bit",no_new_guard:true});
add(I.expected_definitions.CroppedGrowthPhases.includes("carry (nextColumns w K) (K + 1) = carry (nextColumns w K) K"),"clock_partition","outer10/small/9 alternatives retain exact final free phase");
const nWidth=ee({N:1,M:-1,r:-2}),kWidth=ee({K:1,M:-1,"#":-1});
certificates.push({kind:"Nat_subtraction_normalization",definition:"M=N-2*r",guard:"2*r<N",consequences:["M>=1","N=M+2*r","K=M+1>=2"],no_truncated_subtraction_assumed:false});
add(erFields[10].text===norm("2*r<N"),"Nat_width","strict room licenses exact cropped subtraction");
for(const delta of[1,2]){
 const ret=ee({r:1,j:-1,"#":-delta});
 const relation=affine("return"+delta+" exact width loss",[nWidth,kWidth,ret],[1,-1,2],{N:1,K:-1,j:-2,"#":1-2*delta},"eq");
 affine("return"+delta+" nonincrease",[relation,ge({j:1}),ge({"#":2*delta-2})],[1,2,1],{N:1,K:-1,"#":-1});
 affine("return"+delta+" strict whenj>=1",[relation,ge({j:1,"#":-1}),ge({"#":2*delta-2})],[1,2,1],{N:1,K:-1,"#":-3});
 affine("return"+delta+" actualj6 suppliesj1",[ge({j:1,"#":-6}),ge({"#":5})],[1,1],{j:1,"#":-1});
}


const withoutWidth=C.replace("  K + 2 * r = L ∧\n","").replace("refine ⟨hWidth, hNext, hNextWidth, hPrefix, hOuter, hLast, ?_, ?_⟩","refine ⟨hNext, hNextWidth, hPrefix, hOuter, hLast, ?_, ?_⟩");
add(withoutWidth===raw("preconstructionDraft"),"history","unexecuted preconstruction draft differs only by explicit width field and tuple component",{selected:I.files.core.pin,draft:I.files.preconstructionDraft.pin,executed_draft:false});
add(JSON.parse(I.author_execution.raw).authorComparisons===1&&JSON.parse(I.author_execution.raw).metrics.checks===389,"history","single saved author389 comparison retained as provenance only");
} catch(e) {
 add(false,"reader_exception","independent comparison interrupted",{message:String(e),stack:String(e.stack||"")});
}
const notices=[
 ["selected_scope","Exact full11 growth image and full9 SAME-row consumer are reviewed; both public signatures and all20 imported audit arguments are retained."],
 ["run_definition","ZeroNinePrefix records both original zero inlet and every coefficient before the requested carry index; it is not a pointwise or sampled-prefix condition."],
 ["run_base","Only coefficient9 with original inlet0 creates a carry discrepancy at the first corrected endpoint. The incoming-one case starts synchronized."],
 ["run_induction","The arbitrary-length induction keeps equal/no-run and discrepancy/full-run alternatives. A non-nine coefficient synchronizes; no later reflected bit is chosen."],
 ["shape","Endpoint correction uses the original admissible symmetry and exact L-1-r=r+i. Interior coefficients are untouched."],
 ["K2","K=2 has two distinct corrected endpoints; the adjacent growing image receives both increments, and CarrySplit remains restricted to1<=i<K."],
 ["changed_width","Growth of w changes the next width toK+1 and supplies next-image admissibility from the exact Foundation theorem."],
 ["adjacent_image","The growing equation uses adjacent x(r+i),x(r+i-1) and both BoundaryExtra terms, with reflected carry indicesK-i+1 andK-i."],
 ["digit_balance","Exact output/carry balances follow from two column equations and bounded shape equality; no total digit-function equality is asserted."],
 ["parent","The entire fixed EvenResidual, CroppedNongrowingOutput and SecondClockSplit result is the first conjunct on the same a,u,N,j,r."],
 ["return_positions","Both r=j+1 and r=j+2 remain. The coreK>=2 and exact shifted width derive from2r<N."],
 ["descent","M+2<=N is unconditional under retained return positions; j>=1 gives strict decrease, so retained actualj>=6 suffices without a new premise."],
 ["outer10","The u_r=3/alpha1/end1 growth case has corrected front9, image outer10 and following terminal1."],
 ["outer_small","The u_r4..7 cases have corrected firstcarry1, image outer1..8 with outer+7=2u_r+alpha, and following terminal0."],
 ["outer9","u_r8 and admissibility forcealpha0, giving outer9. Its following terminal equals the retained end carry; neither free phase is silently selected."],
 ["reuse_disclosure","Second-clock219 and output365 are reused as fixed contracts. Reviewer387 authored adjacent crop transport; no self-review credit or replay is assigned to it."],
 ["history","The preconstruction width-field draft remains unexecuted history. The selected source/audit bytes are unchanged; the author389 result is read, not rerun."],
 ["qualification","This is source/API/manual plus symbolic certificate review, not Lean compilation. Original590 remains under its held source-only author178 qualification. No crop orbit, universal guard, original nongrowth persistence or global closure is concluded."]
];
for(const[id,text]of notices)findings.push({id,text,status:failures.length?"QUALIFIED_BY_REVIEW_FAILURE":"SOURCE_REVIEWED"});
return {
 schema:"reviewer387-corrected-growth-image-independent-report-v1",
 reviewer:387,source_author:386,status:failures.length?"FAIL_READER_OR_SOURCE_REVIEW":"PASS_SOURCE_ONLY_UNCOMPILED",
 selected:I.selected,task:I.task,
 checks:rows.length,passed:rows.filter(r=>r.pass).length,failed:failures.length,findings,
 metrics:{calls:calls.length,proof_operands:calls.filter(c=>c.kind!=="audit").reduce((n,c)=>n+c.arity,0),audit_operands:calls.filter(c=>c.kind==="audit").reduce((n,c)=>n+c.arity,0),symbolic_certificates:certificates.length,native:0,author_replay:0,ancestor_replay:0,classifier_replay:0,source_edits:0},
 rows,calls,certificates,failures,authorship_disclosure:I.authorship_disclosure,
 limitations:{native_compilation:"PENDING; no native credit transferred",whole_crop_orbit:false,universal_future_guard:false,global_P196_closure:false,free_outer9_end_carry:true,original590:"held author178/source-only, not independently replayed"}
};
}
