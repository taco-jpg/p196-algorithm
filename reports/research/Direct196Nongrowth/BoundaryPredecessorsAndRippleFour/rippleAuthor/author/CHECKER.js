function compareActualRippleFour(I){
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
 const p=H.textPin(f.raw);
 add(["bytes","sha256","git_blob"].every(k=>p[k]===f.pin[k]),"identity",role+" exact frozen source body",{computed:p,expected:f.pin});
}
for(const[name,role,arity,names]of[
 ["nongrowing_four_ripple_isolation","core",11,["u","w","L","r","K","hu","hRoom","hUZero","hLow","hSmall","hImage"]],
 ["even_residual_growth_ripple_four","consumer",9,["a","u","N","j","r","hu","hUZero","hEven","hCrop"]]
]){
 const q=sig(raw(role),name),ar=role==="core"?"coreAudit":"consumerAudit";
 const aq=sig(raw(ar).replace(/^example\b/m,"theorem importedAudit"),"importedAudit");
 add(q.names.length===arity&&eq(q.names,names),"public_API",name+" exact full"+arity,{source_type:q.source_type});
 add(norm(q.source_type)===norm(aq.source_type),"audit",name+" complete applied audit type");
 const module=role==="core"?"NongrowingFourRippleIsolation":"EvenResidualGrowthRippleFour";
 add(raw(ar).includes("#print axioms P196.Direct196Nongrowth."+module+"."+name),"audit",name+" full axiom query");
 add(raw(role).includes("#print axioms "+name),"audit",name+" source axiom query");
}
for(const[name,arity]of[["small_nongrowing_image",8],["nine_image_forces_four",4],["nonempty_zero_nine_prefix_phase",11]]){
 const q=sig(C,name);add(q.names.length===arity,"private_API",name+" full local signature",{source_type:q.source_type,arity:q.names.length});
}
for(const role of["core","coreAudit","consumer","consumerAudit"]){
 add(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(raw(role)),"source",role+" no hole or added axiom");
 add(raw(role).includes("set_option autoImplicit false")&&raw(role).includes("set_option Elab.async false"),"source",role+" explicit environment");
}
add(eq(C.match(/^import .+$/gm),["import P196.Direct196Nongrowth.CorrectedGrowthImage"]),"imports","new core exact existing growth-image import");
add(eq(S.match(/^import .+$/gm),["import P196.Direct196Nongrowth.NongrowingFourRippleIsolation","import P196.Direct196Nongrowth.EvenResidualGrowthImage"]),"imports","new consumer exact two imports");
add(norm(bare(C,"FourRippleIsolation","def").body)===norm(I.expected_definition),"result","entire refined carry split and outside-phase equality retained");
const d=prop(bare(raw("growth"),"GrowthImageTransport","def").body);
add(eq(proj(d,[2,2,2,1]),prop("∀ i, 1 ≤ i → i < K → CarrySplit x w r i")),"projections","old hImage.2.2.2.1 is exactly every interior carry split");
add(norm(bare(raw("growth"),"ZeroNinePrefix","def").body)===norm("carry x r = 0 ∧ ∀ k, k < i → x (r + k) = 9"),"result","exception retains complete zero inlet and all-nine prefix");
const newType=sig(S,"even_residual_growth_ripple_four"),oldType=sig(raw("parent"),"even_residual_growth_image");
const joint=top(newType.returnType).filter(x=>x[1]==="∧");
add(joint.length===1,"whole_parent","single outer conjunction wraps entire old consumer");
add(norm(strip(newType.returnType.slice(0,joint[0]?.[0]??0)))===norm(oldType.returnType),"whole_parent","whole old result is literal left conjunct");
add(norm(newType.binderText)===norm(oldType.binderText),"whole_parent","original nine callers unchanged");
add(!newType.binderText.includes("hRoom")&&!newType.binderText.includes("Guard")&&!newType.binderText.includes("hWGrow"),"whole_parent","no new actual room, guard or growth caller");
has("consumer","refine ⟨hParent, ?_⟩","whole-parent proof packaging");
has("consumer","let M := N - 2 * r\n  let v := nextColumns (Crop a r) M\n  let w := nextColumns v (M + 1)","same cropped rows and widths");
has("consumer","GrowthImageTransport (nextColumns u (N + 1)) w\n        (N + 1) r (M + 1) := (hParent.2 hWGrow).1","exact conclusion-side growth image projection");
has("consumer","⟨_hWhere, hSmall, hLow, _hBack, _hAfterLow, _hPrevious, _hCurrent,\n      _hALow, _hABack, _hAfterALow, hRoom, _hResidual⟩","same EvenResidual field order");
has("core","rw [hIndex, hLow] at hEmit","exact reflected-after index and lowerone substitution");
has("core","have hLowMod : (u r + 1) % 10 = u r + 1 :=\n    Nat.mod_eq_of_lt (by omega)","ordinary modulo reduction with numerator<=9");
has("core","(u r + carry u (L - (r + 1))) % 10 =\n        u r + carry u (L - (r + 1)) :=\n    Nat.mod_eq_of_lt (by omega)","reflected modulo reduction with same free bounded bit");
has("core","rw [hLowMod, hBackMod] at hEmit","both physical modulo expressions are eliminated explicitly");
has("core","(hNine : 9 = 2 * value + 1 + bit) :\n    value = 4 ∧ bit = 0 := by\n  omega","new scalar contract is all-Nat and exactly parity constrained");
has("core","have hFirst := hPrefix.2 0 (by omega)\n    simpa only [Nat.add_zero] using hFirst","nonempty prefix supplies the first coefficient");
has("core","hNine.symm.trans hImage","nine-image equation orientation");
has("core","rcases hSplits i hi0 hi with hEqual | hExceptional","old split cases exhausted without old proof replay");
has("core","⟨hPhase.1, hPhase.2, hExceptional.1,\n          hExceptional.2.1, hExceptional.2.2⟩","exception carries and complete prefix kept exactly");
has("core","exact Or.inl hEqual","synchronized/no-prefix branch unchanged");
has("core","exact False.elim (hNotFour hExceptional.1)","outside returnfour contradiction");
has("core","exact False.elim (hNotZero hExceptional.2.1)","outside reflectedzero contradiction");
for(const c of I.calls)call(c);
const p337=JSON.parse(I.prior337.raw),p711=JSON.parse(I.prior711.raw);
add(H.textPin(I.prior337.raw).git_blob===I.prior337.pin.git_blob&&p337.checks===337,"reuse","exact337 receipt read without execution");
add(H.textPin(I.prior711.raw).git_blob===I.prior711.pin.git_blob&&p711.metrics.checks===711,"reuse","new590711 receipt externally bound");
add(p711.files.some(f=>f.git_blob===I.files.actual590.pin.git_blob),"reuse","711 receipt binds exact held590 source");
add(/93fb/.test(p711.qualification),"qualification","earlier93fb pending scope remains explicit");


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


euclid("ordinary small coefficient plus lowerone",{u:1,"#":1},{},{u:[0,8]},{u:1,"#":1});
euclid("reflected small coefficient plus freebit",{u:1,a:1},{},{u:[0,8],a:[0,1]},{u:1,a:1});
identity("physical small emission",{u:2,a:1,"#":1},sum([1,{u:1,"#":1}],[1,{u:1,a:1}]));
const image=ee({t:1,u:-2,a:-1,"#":-1}),nine=ee({t:1,"#":-9});
const equation=affine("nonempty nine-prefix equation2u+alpha=8",[nine,image],[1,-1],{u:2,a:1,"#":-8},"eq");
const upper=roundUpper("integer upperu4",affine("2u<=8",[equation,ge({a:1})],[-1,1],{"#":8,u:-2}),"u",2,8);
const lower=roundLower("integer loweru4",affine("2u>=7",[equation,ge({"#":1,a:-1})],[1,1],{u:2,"#":-7}),"u",2,7);
const uFour=ee({u:1,"#":-4});
const antisymm={kind:"Nat_antisymmetry",lower,upper,result:uFour};
certificates.push(antisymm);
add(sameV(lower.v,uFour.v)&&sameV(upper.v,sum([-1,uFour.v])),"Nat_antisymmetry","lower4 and upper4 force exactly4",antisymm);
affine("following reflectedbitzero",[equation,uFour],[1,-2],{a:1},"eq");
identity("reflected subtraction indices under r<L",{L:1,r:-1,"#":-1},{L:1,r:-1,"#":-1});
affine("actual room derives internally",[ge({N:1,r:-2,"#":-1}),ge({r:1}),ge({"#":1})],[1,1,1],{N:1,r:-1});
const prefixCertificate={kind:"bounded_universal_projection",premises:["1<=i","carry T r=0 and forall k<i,T(r+k)=9"],index:0,conclusion:"T r=9",retained:"entire carry T r=0 and all-nine prefix in exceptional conclusion"};
certificates.push(prefixCertificate);
add(sig(C,"nonempty_zero_nine_prefix_phase").binderText.includes("hPositive : 1 ≤ i"),"logic","positive prefix admits index0",prefixCertificate);
certificates.push({kind:"propositional_refinement",old:"(equal and notprefix) or(cropcarry1 and originalcarry0 and prefix)",implication:"prefix ->u4 andalpha0",new:"unchanged equal branch or(u4 andalpha0 andcropcarry1 andoriginalcarry0 andprefix)"});
add(I.expected_definition.includes("carry w i = 1 ∧ carry (nextColumns u L) (r + i) = 0 ∧ ZeroNinePrefix"),"logic","necessary phase does not replace the complete exceptional condition");
certificates.push({kind:"outside_phase_consequence",premise:"u!=4 oralpha!=0",refined_exception:"u=4 andalpha=0 andexactprefix",conclusion:"equal interior carries",sufficiency_claim:false});
add(!I.expected_definition.includes("u r = 4 →"),"logic","returnfour condition is not asserted sufficient for ripple");


} catch(e){add(false,"reader_exception","new delta comparison interrupted",{message:String(e),stack:String(e.stack||"")});}
const fs=[
 ["scope","New full11 generic and same full9 additive consumer; only the new delta is compared."],
 ["physical_emission","Exact small nongrowing emission at r is2*u_r+1+alpha, with alpha the original following reflected carry."],
 ["modulo","Both physical modulo numerators stay below10 fromu_r<=8, lowerone and binaryalpha; no original three-NG reset is used."],
 ["nonempty_prefix","Index0 of a nonempty ZeroNinePrefix forces T_r=9; the zero inlet and the remaining whole prefix stay explicit."],
 ["Nat_parity","The all-Nat equation2*u_r+alpha=8 withalpha<=1 forcesu_r4 andalpha0 by integer lower/upper cuts."],
 ["exception","The refined exceptional branch retains corrected carry1, shifted original carry0 and the full zero-inlet/all-nine prefix."],
 ["outside_phase","Outsideu_r4/reflectedafter0, every interior corrected carry equals the shifted original image carry."],
 ["necessary_only","The r4/alpha0 phase is necessary only; no sufficiency, local-orbit existence or global exclusion is inferred."],
 ["parent","The complete prior consumer9 result is retained as one explicit left conjunct on the samea,u,N,j,r."],
 ["growth_room","Growth remains conclusion-side, andr<N+1 comes from existing2r<N; no new actual caller or guard."],
 ["reuse","Exact337 and later actual590711 are reused unchanged; the93fb pending parent qualification remains."],
 ["provenance","One construction and this new source/API/symbolic author comparison only; no native, ancestor or classifier replay."]
];
for(const[id,text]of fs)findings.push({id,text,status:failures.length?"QUALIFIED":"AUTHOR_SOURCE_CHECKED"});
return{
 schema:"author387-actual-growth-ripple-four-comparison-report-v1",author:387,
 status:failures.length?"FAIL_NEW_DELTA_REVIEW":"PASS_SOURCE_ONLY_UNCOMPILED",
 selected:I.selected,task:I.task,checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:failures.length,
 findings,metrics:{calls:calls.length,proof_operands:calls.filter(x=>x.kind!=="audit").reduce((n,x)=>n+x.arity,0),audit_operands:calls.filter(x=>x.kind==="audit").reduce((n,x)=>n+x.arity,0),symbolic_certificates:certificates.length,new_scalar_contracts:1,native:0,old_comparison_replay:0},
 rows,calls,certificates,failures,independent_peer:"PENDING",source_corrections:0,
 qualifications:["Source/API author comparison is not Lean compilation.","Original93fb independent review remains pending.","No new global guard, nongrowth reset, cropped orbit or global closure."]
};
}
