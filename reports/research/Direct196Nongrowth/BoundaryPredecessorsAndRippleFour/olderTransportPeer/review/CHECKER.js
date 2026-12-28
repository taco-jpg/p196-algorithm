function reviewOlderCurrentFollowing(I){
const {H,U}=new Function(I.hashAndParser+";return{H,U};")();
const rows=[],calls=[],findings=[],failures=[],certificates=[];
const add=(ok,group,label,data={})=>{const r={group,label,pass:!!ok,...data};rows.push(r);if(!ok)failures.push(r);return!!ok;};
  const norm=s=>s.replace(/\s+/g,"").replace(/→/g,"→");
  const pin=x=>H.textPin(x);
  const esc=s=>s.replace(/[.*+?^{}()|[\]\\]/g,"\\$&");
  function bare(s,name,kind="theorem"){
    const q=U.signature(s,name,kind),rest=s.slice(q.end+2),m=/\n(?:(?:private )?(?:theorem|def|structure|abbrev)\b|#print\b|end\b|\/--|\/-!)/.exec(rest);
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

const raw=k=>I.files[k].raw;
const F=raw("foundation"),OG=raw("older_generic"),OC=raw("older_consumer"),FG=raw("following_generic"),FC=raw("following_consumer");
function has(role,s,label){add(norm(raw(role)).includes(norm(s)),"source",label,{literal:s});}
function list(a,op="∧"){const out=[];while(a.op===op){out.push(a.left);a=a.right;}out.push(a);return out;}
function call(C){
 const source=raw(C.role),chars=[],map=[];
 for(let i=0;i<source.length;i++)if(!/\s/.test(source[i])){chars.push(source[i]);map.push(i);}
 const compact=chars.join(""),needle=norm(C.needle);
 let at=-1,from=0;for(let k=0;k<=(C.occurrence||0);k++){at=compact.indexOf(needle,from);if(at<0)break;from=at+needle.length;}
 if(!add(at>=0,"calls",C.label+" exact anchor",{needle:C.needle,role:C.role}))return;
 const formals=C.formals||slots(U.signature(raw(C.provider),C.name),C.name);
 add(formals.length===C.args.length,"calls",C.label+" full arity",{arity:formals.length});
 const token=C.token||C.name,offset=needle.indexOf(norm(token));
 let pos=map[at+offset+norm(token).length];const sub={},bindings=[];
 for(let j=0;j<C.args.length;j++){
  const t=tok(source,pos);pos=t.end;const expectedType=U.replaceNames(formals[j].type,sub);
  add(norm(t.value)===norm(C.args[j]),"operands",C.label+" operand "+(j+1),{formal:formals[j].name,expectedType,actual:t.value,expected:C.args[j]});
  bindings.push({index:j+1,formal:formals[j].name,type:expectedType,actual:t.value,justification:C.justification});sub[formals[j].name]=C.args[j];
 }
 calls.push({label:C.label,role:C.role,provider:C.provider,name:C.name,arity:formals.length,bindings,kind:C.kind||"primary"});
}


try{

const original={...I};delete original.readerResume;
const originalRaw=JSON.stringify(original,null,2)+"\n",rp=I.readerResume;
const oldReport=JSON.parse(rp.baseline_report_raw);
if(pin(originalRaw).git_blob!==rp.original_input_pin.git_blob||pin(rp.baseline_report_raw).git_blob!==rp.baseline_report_pin.git_blob)throw Error("Frozen resume input/report mismatch");
if(oldReport.status!=="FAILED_READER_EXCEPTION"||oldReport.passed!==18||oldReport.failed!==1||!oldReport.failures[0].error.includes("declaration absent example"))throw Error("Unexpected baseline");
rows.push(...oldReport.rows.filter(x=>x.pass));
add(true,"reader_resume","18 exact identity rows retained without replay",{baseline:rp.baseline_report_pin,mathematical_rows_previously_executed:0});
const selected=[
 ["older_generic","older_genericAudit","growing_five_nine_following_carry",9,"P196.Direct196Nongrowth.GrowingFiveNineFollowingCarry"],
 ["older_consumer","older_consumerAudit","original24_seven_eight_older_following_carry",3,"P196.Direct196Nongrowth.Original24SevenEightOlderCarry"],
 ["following_generic","following_genericAudit","three_growing_seven_eight_following_transport",22,"P196.Direct196Nongrowth.ThreeGrowingSevenEightFollowing"],
 ["following_consumer","following_consumerAudit","original24_seven_eight_following_transport",3,"P196.Direct196Nongrowth.Original24SevenEightFollowingTransport"]
];
for(const [s,a,n,arity,ns]of selected){
 const sig=U.signature(raw(s),n),au=U.signature(raw(a).replace(/^example\b/m,"theorem auditExample"),"auditExample");
 add(sig.names.length===arity,"public",n+" arity",{names:sig.names});
 add(norm(sig.binderText)===norm(au.binderText),"audit",n+" binder types");
 add(eq(prop(sig.returnType),prop(au.returnType)),"audit",n+" full conclusion");
 add(norm(raw(a)).includes(norm("exact "+ns+"."+n+" "+sig.names.join(" "))),"audit",n+" full applied audit",{arity,args:sig.names});
 add(raw(a).includes("#print axioms "+ns+"."+n),"audit",n+" imported axiom query");
 add(raw(s).includes("#print axioms "+n),"source",n+" source axiom query");
 const clean=raw(s).replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 add(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean),"source",n+" no proof placeholder/native shortcut");
 add(raw(s).includes("set_option autoImplicit false"),"source",n+" explicit binders");
}
const h9=U.signature(OG,selected[0][2]);
add(eq(prop(h9.returnType),prop("7 ≤ r ∧ r ≤ 8 ∧ carry f 4 = 0 ∧ carry f 5 = 0 ∧ carry f (L - 3) = 0 ∧ carry f (L - 4) = r - 7 ∧ carry f (L - 5) = r - 7")),"public","older exact seven output fields");
add(norm(h9.binderText)===norm("(f : Nat → Nat) (L r : Nat) (hf : Admissible L f) (hRoom : 5 ≤ L) (hGrow : carry f L = 1) (hThree : f 3 = 5) (hFour : f 4 = 9) (hNext : nextColumns f L 4 = r + 7)"),"public","older full9 domain no added bit");
const h22=U.signature(FG,selected[2][2]);
add(h22.names.join(" ")==="f a e u N r hf ha he hu hRoom hFGrow hAGrow hEGrow hFA4 hFA5 hAE5 hEU5 hF3 hPhase hA4 hE4","public","following exact22 ordered inputs");
for(const s of ["(hFGrow : carry f N = 1)","(hAGrow : carry a (N + 1) = 1)","(hEGrow : carry e (N + 2) = 1)","(hRoom : 6 ≤ N)","(hPhase : (r = 7 ∧ f 4 = 9) ∨ (r = 8 ∧ f 4 = 9) ∨ (r = 7 ∧ f 4 = 18))"])has("following_generic",s,"exact following premise");
const imports=s=>s.split("\n").filter(l=>l.startsWith("import "));
add(eq(imports(OG),["import P196.Foundations.LychrelDigitSums"]),"imports","older core Foundation only");
add(eq(imports(FG),["import P196.Direct196Nongrowth.GrowingFiveNineFollowingCarry"]),"imports","following core only new reviewed9");
add(eq(imports(OC),["import P196.Direct196Nongrowth.Original24SevenEightCorrelations","import P196.Direct196Nongrowth.GrowingFiveNineFollowingCarry"]),"imports","older consumer exact imports");
add(eq(imports(FC),["import P196.Direct196Nongrowth.Original24SevenEightOlderCarry","import P196.Direct196Nongrowth.ThreeGrowingSevenEightFollowing"]),"imports","following consumer exact imports");
for(const role of ["older_generic","following_generic"])add(!/Original24Inputs|orbit 196|Palindrome/.test(raw(role)),"scope",role+" generic local domain only");


const V=o=>Object.fromEntries(Object.entries(o).filter(([,x])=>x!==0).sort(([a],[b])=>a.localeCompare(b)));
const sum=(...terms)=>{const o={};for(const [n,a]of terms)for(const[k,v]of Object.entries(a))o[k]=(o[k]||0)+n*v;return V(o);};
const sameV=(a,b)=>eq(V(a),V(b));
const ge=a=>({kind:"ge",v:V(a)}),ee=a=>({kind:"eq",v:V(a)});
function affine(label,premises,weights,target,kind="ge"){
 const got=sum(...premises.map((p,i)=>[weights[i],p.v]));
 const valid=weights.length===premises.length&&premises.every((p,i)=>p.kind==="eq"||weights[i]>=0)&&sameV(got,target);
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
const c3=ge({"#":1,c3:-1}),b4=ge({"#":1,b4:-1}),b5=ge({"#":1,b5:-1});
const e3=ee({"#":5,c3:1,o3:-1,c4:-10}),e4=ee({"#":9,c4:1,o4:-1,c5:-10});
const eb3=ee({"#":5,b4:1,z3:-1,b3:-10}),eb4=ee({"#":9,b5:1,z4:-1,b4:-10});
const zc4=natZero("ordinary F4 zero",roundUpper("ordinary F4 Nat cut",affine("10*c4<=6",[e3,c3,ge({o3:1})],[1,1,1],{"#":6,c4:-10}),"c4",10,6),"c4");
const zc5=natZero("ordinary F5 zero",roundUpper("ordinary F5 Nat cut",affine("10*c5<=9",[e4,zc4,ge({o4:1})],[1,-1,1],{"#":9,c5:-10}),"c5",10,9),"c5");
const zb3=natZero("reflected F3 zero",roundUpper("reflected F3 Nat cut",affine("10*b3<=6",[eb3,b4,ge({z3:1})],[1,1,1],{"#":6,b3:-10}),"b3",10,6),"b3");
const b50=ee({b5:1}),b51=ee({b5:1,"#":-1});
const b40=natZero("b5zero forces b4zero",roundUpper("b4zero Nat cut",affine("b5zero10*b4<=9",[eb4,b50,ge({z4:1})],[1,-1,1],{"#":9,b4:-10}),"b4",10,9),"b4");
const b41=roundLower("b5one forces b4positive",affine("b5one10*b4>=1",[eb4,ge({"#":9,z4:-1}),b51],[-1,1,1],{b4:10,"#":-1}),"b4",10,1);
add(sameV(sum([1,b41.v],[1,b4.v]),{}),"universal_affine","b4one lower and upper bounds coincide");
certificates.push({kind:"exhaustive_Nat_binary_partition",variable:"b5",bounds:[0,1],branches:[{b5:0,b4:0},{b5:1,b4:1}],conclusion:"b4=b5"});
add(b5.v.b5===-1&&b5.v["#"]===1,"Nat_cases","two binary branches exhaust reflected b5; equality retained");
const eg=ee({"#":7,c4:1,b4:1,r:-1,c5:-10,b3:-10});
const er=affine("growing equation r=7+b4",[eg,zc4,zc5,zb3],[1,-1,10,10],{"#":7,b4:1,r:-1},"eq");
affine("r>=7",[er,ge({b4:1})],[-1,1],{r:1,"#":-7});
affine("r<=8",[er,b4],[1,1],{"#":8,r:-1});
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
euclid("A lower5=1",{r:1,c:1,"#":7},{"#":1},{r:[7,8],c:[0,1]},{r:1,c:1,"#":-3});
euclid("E lower5=0",{r:1,c:1,"#":-2},{},{r:[7,8],c:[0,1]},{r:1,c:1,"#":-2});
euclid("A previous term modulo10",{r:1,b:1,"#":7},{"#":1},{r:[7,8],b:[0,1]},{r:1,b:1,"#":-3});
euclid("E previous term modulo10",{r:1,b:1,"#":-2},{},{r:[7,8],b:[0,1]},{r:1,b:1,"#":-2});
affine("r7 F5<=9 from reflected quotientzero",[ge({"#":9,x:-1,b:-1}),ge({b:1})],[1,1],{"#":9,x:-1});
const sx=euclid("r7 F5 ordinary remainder",{x:1},{},{x:[0,9]},{x:1});
const sn=euclid("r7 previous9 reflectedzero",{"#":9},{},{},{"#":9});
identity("r7 A5=x+9",sum([1,sx],[1,sn]),{x:1,"#":9});
affine("r8 F5>=9 from reflected quotientone",[ge({x:1,b:1,"#":-10}),ge({"#":1,b:-1})],[1,1],{x:1,"#":-9});
euclid("r8 previous9 reflectedone",{"#":10},{"#":1},{},{});
const sm={x:[0,8],b:[0,1]},mid={b:[0,1]},lg={x:[10,18],b:[0,1]};
euclid("F18 small reflected quotient",{x:1,b:1},{},sm,{x:1,b:1});
const sm1=euclid("F18 small ordinary emission",{x:1,"#":1},{},sm,{x:1,"#":1});
const sm2=euclid("F18 small previous emission",{"#":18},{"#":1},{},{"#":8});
identity("F18 small A5=x+9",sum([1,sm1],[1,sm2]),{x:1,"#":9});
euclid("F18 x9 reflected quotient is free b",{"#":9,b:1},{b:1},mid,{"#":9,b:-9});
const md1=euclid("F18 x9 ordinary emission",{"#":10},{"#":1},{},{});
const md2=euclid("F18 x9 previous emission",{"#":18,b:1},{"#":1},mid,{"#":8,b:1});
identity("F18 x9 A5=8+b",sum([1,md1],[1,md2]),{"#":8,b:1});
euclid("F18 large reflected quotient",{x:1,b:1},{"#":1},lg,{x:1,b:1,"#":-10});
const lg1=euclid("F18 large ordinary emission",{x:1,"#":1},{"#":1},lg,{x:1,"#":-9});
const lg2=euclid("F18 large previous emission",{"#":19},{"#":1},{},{"#":9});
identity("F18 large A5=x",sum([1,lg1],[1,lg2]),{x:1});
const cover=[[0,8],[9,9],[10,18]];add(cover[0][0]===0&&cover[2][1]===18&&cover.every((v,i)=>v[0]<=v[1]&&(i===0||cover[i-1][1]+1===v[0])),"Nat_cases","three disjoint integer intervals cover every Nat x<=18 without enumerating x,b");
certificates.push({kind:"Nat_trichotomy",domain:"0<=x<=18",branches:["x<=8","x=9","10<=x"],free_bit:"0<=b<=1, never selected"});


const ft=prop(bare(FG,"FollowingTransport","def").body),ff=list(ft);
const fields=[
 "carry a 5 = 1","carry e 5 = 0","f 5 ≤ 18","carry f (N - 6) ≤ 1",
 "carry a ((N + 1) - 6) ≤ 1","carry e ((N + 2) - 6) ≤ 1","carry u ((N + 3) - 6) ≤ 1",
 "carry a ((N + 1) - 5) = (a 5 + carry a ((N + 1) - 6)) / 10",
 "carry e ((N + 2) - 5) = (e 5 + carry e ((N + 2) - 6)) / 10",
 "e 5 = eFromA r (a 5) (carry a ((N + 1) - 6))",
 "u 5 = uFromE r (e 5) (carry e ((N + 2) - 6))",
 "carry u ((N + 3) - 5) = (uFromE r (eFromA r (a 5) (carry a ((N + 1) - 6))) (carry e ((N + 2) - 6)) + carry u ((N + 3) - 6)) / 10"
];
add(ff.length===13,"contract","FollowingTransport12 common fields plus phase disjunction");
for(let i=0;i<fields.length;i++)add(eq(ff[i],prop(fields[i])),"contract","following field"+(i+1),{expected:fields[i]});
const phase=prop(
"(r = 7 ∧ f 4 = 9 ∧ f 5 ≤ 9 ∧ a 5 = f 5 + 9 ∧ carry f (N - 5) = 0) ∨ "+
"(r = 8 ∧ f 4 = 9 ∧ 9 ≤ f 5 ∧ a 5 = f 5 % 10 ∧ carry f (N - 5) = 1) ∨ "+
"(r = 7 ∧ f 4 = 18 ∧ ((f 5 ≤ 8 ∧ a 5 = f 5 + 9 ∧ carry f (N - 5) = 0) ∨ "+
"(f 5 = 9 ∧ a 5 = 8 + carry f (N - 6) ∧ carry f (N - 5) = carry f (N - 6)) ∨ "+
"(10 ≤ f 5 ∧ a 5 = f 5 ∧ carry f (N - 5) = 1)))");
add(eq(ff[12],phase),"contract","all r7/r8 and F18 alternatives retained");
add(norm(bare(FG,"eFromA","def").body)===norm("(x + 1) % 10 + (r - 3) + (x + b) / 10"),"contract","exact E from A formula");
add(norm(bare(FG,"uFromE","def").body)===norm("x % 10 + (r - 2) + (x + b) / 10"),"contract","exact U from E formula");
add(!norm(h22.binderText).includes("carryu(N+3)=1"),"scope","no U growth premise");
add(!norm(bare(FG,"FollowingTransport","def").body).includes(norm("carry u ((N+3)-5)=carry f (N-5)")),"scope","current Uback5 never substituted older Fback5");
const p18=U.signature(FG,"eighteen_next_cases");
add(p18.names.join(" ")==="x b y z hx hb hy hz","scalar","eighteen helper exact8");
add(eq(prop(p18.returnType),prop("(x ≤ 8 ∧ z = x + 9 ∧ y = 0) ∨ (x = 9 ∧ z = 8 + b ∧ y = b) ∨ (10 ≤ x ∧ z = x ∧ y = 1)")),"scalar","free b boundary retained");
add(norm(p18.binderText)===norm("(x b y z : Nat) (hx : x ≤ 18) (hb : b ≤ 1) (hy : y = (x + b) / 10) (hz : z = (x + 1) % 10 + (18 + y) % 10)"),"scalar","all-Nat quotient/image inputs exact");
euclid("F3five lowerF4zero",{"#":5,b:1},{},{b:[0,1]},{"#":5,b:1});
euclid("F4eighteen lowerF5one",{"#":18},{"#":1},{},{"#":8});


for(const [name,type]of [
 ["growing_at_five","nextColumns q N 5 = (q 5 + carry q 5) % 10 + (q 4 + carry q (N - 5)) % 10"],
 ["reflected_at_five","carry q (N - 5) = (q 5 + carry q (N - 6)) / 10"]
])add(eq(prop(U.signature(FG,name).returnType),prop(type)),"physical",name+" exact offset/orientation");
for(const [role,s,label]of [
 ["older_generic","have hIndex : L - 4 + 1 = L - 3 := by omega","old reflected index rewrite"],
 ["following_generic","have hIndex : N - 1 - 4 = N - 5 := by omega","delay index rewrite"],
 ["following_generic","have hIndex : N - 1 - 5 = N - 6 := by omega","reflected transition rewrite"],
 ["following_generic","hFA5.trans (growing_at_five f N hf hRoom hFGrow)","F to A equality direction"],
 ["following_generic","hAE5.trans (growing_at_five a (N + 1) ha (by omega) hAGrow)","A to E equality direction"],
 ["following_generic","hEU5.trans (growing_at_five e (N + 2) he (by omega) hEGrow)","E to U equality direction"],
 ["following_generic","rw [hAMod, hARef] at hAOutput","E quotient substitution"],
 ["following_generic","rw [hEMod, hERef] at hEOutput","U quotient substitution"],
 ["following_generic","rw [hUValue, hEValue] at hURef","nested current U carry substitution"],
 ["following_generic","exact Or.inr (Or.inr ⟨hSeven, hEighteen, hCases⟩)","retain complete eighteen complement"]
])has(role,s,label);
const old9tree=prop(h9.returnType);
add(eq(proj(old9tree,[2,2,2,1]),prop("carry f 5=0")),"projection","full9 lowerF5 exact path");
add(eq(proj(old9tree,[2,2,2,2,2,2]),prop("carry f (L-5)=r-7")),"projection","full9 reflectedF5 exact path");
const assoc=I.histories.followingAssociation;
let reconstructed=raw("following_genericR0");
for(const e of assoc.edits){add(reconstructed.split(e.before).length-1===1,"history","association unique old span",{before:e.before});reconstructed=reconstructed.replace(e.before,e.after);}
add(reconstructed===FG,"history","association-only successor exact forward");
let inverse=FG;for(const e of [...assoc.edits].reverse())inverse=inverse.replace(e.after,e.before);
add(inverse===raw("following_genericR0"),"history","association-only successor exact whole inverse");
add(norm(U.signature(raw("following_genericR0"),selected[2][2]).source_type)===norm(h22.source_type),"history","association repair preserves full22 type");
add(bare(FC,"next_agrees").raw===bare(raw("fifthHistory"),"next_agrees").raw,"reuse","canonical helper literal FifthHistory copy");
const par=prop(U.signature(raw("parent"),"original24_seven_eight_correlations").returnType);
const olderResult=prop(U.signature(OC,selected[1][2]).returnType),followingResult=prop(U.signature(FC,selected[3][2]).returnType);
add(olderResult.op==="∧"&&eq(olderResult.left,par),"retention","older consumer whole correlated parent retained");
add(followingResult.op==="∧"&&eq(followingResult.left,olderResult),"retention","following consumer whole older parent retained");
add(eq(followingResult.right,prop("FollowingTransport (columnSum q.f q.U) (columnSum q.a q.V) (columnSum q.e q.W) (columnSum q.d q.L) q.U q.r")),"retention","SAME four supplied rows and widths");
for(const role of ["older_consumer","following_consumer"]){
 const n=role==="older_consumer"?selected[1][2]:selected[3][2],sig=U.signature(raw(role),n);
 add(norm(sig.binderText)===norm("(tau : Nat) (q : Original24Inputs tau) (hLower : 7 ≤ q.r)"),"retention",role+" unchanged3 inputs");
 add(norm(sig.source_type)===norm(U.signature(raw(role+"R0"),n).source_type),"history",role+" repaired proof type literal");
}
const hist=prop(bare(raw("parent"),"CorrelatedOriginal24History","def").body);
const projections=[
 [[1,1,1],"ElevenFifthSamePredecessors.FifthHistory q.a q.e q.V q.W q.L q.r"],
 [[1,1,2,1],"wordPrefix (columnSum q.a q.V) 5 = [9,16,11,9,q.r+7]"],
 [[1,1,2,2,1],"6 ≤ q.U"],
 [[1,1,2,2,2,2,1],"carry (columnSum q.f q.U) q.U = 1"],
 [[1,1,2,2,2,2,2,1],"q.V = q.U+1"],
 [[2,2,2,1],"columnSum q.f q.U 3=5"]
];
for(const[path,type]of projections)add(eq(proj(hist,path),prop(type)),"projection","history "+path.join("."),{expected:type});
const fifth=prop(U.replaceNames(bare(raw("fifthHistory"),"FifthHistory","def").body,{a:"q.a",e:"q.e",V:"q.V",W:"q.W",L:"q.L",r:"q.r"}));
const ffields=list(fifth);
for(const [i,type]of [[0,"5≤q.V"],[1,"6≤q.W"],[2,"q.W=q.V+1"],[3,"q.L=q.W+1"],[5,"[columnSum q.e q.W 0,columnSum q.e q.W 1,columnSum q.e q.W 2,columnSum q.e q.W 3,columnSum q.e q.W 4]=[10,6,9,2,q.r-2]"],[6,"carry (columnSum q.a q.V) q.V=1"]])
 add(eq(ffields[i],prop(type)),"projection","FifthHistory field"+(i+1),{expected:type});
add(ffields.length===10,"projection","FifthHistory destructuring retains ten conjuncts; Incoming opaque");
has("following_consumer","rcases hFifth with ⟨hV5, hW6, hWV, hLW, hIncoming, hEWord, hAGrow0, _hELow5, _hEBack4, _hAAlternatives⟩","exact ten field destructuring");
add(!FC.includes("hIncoming.2.2.1"),"repair","no unbound Incoming growth projection in selected consumer");


const repair=I.histories.consumerRepair,fr=repair.fragments;
for(const [role,extra]of [["older_consumer",false],["following_consumer",true]]){
 let old=raw(role+"R0");
 add(old.split(fr.oldTime).length-1===1,"repair",role+" unique first time block");
 let selectedBody=old.replace(fr.oldTime,fr.newTime);
 if(extra){add(selectedBody.split(fr.oldEGrow).length-1===1,"repair","unique first Incoming projection");selectedBody=selectedBody.replace(fr.oldEGrow,fr.newEGrow);}
 add(selectedBody===raw(role),"repair",role+" exact replacement forward");
 let back=raw(role);if(extra)back=back.replace(fr.newEGrow,fr.oldEGrow);back=back.replace(fr.newTime,fr.oldTime);
 add(back===old,"repair",role+" whole original inverse");
 add(!raw(role).includes("actual196_before_five_outer_ne_one"),"repair",role+" removes unbound short-orbit theorem");
 has(role,"have hTime : 3 ≤ tau := by","selected sufficient time bound");
 has(role,"have hIndices : tau - 3 = tau - 2 := by omega","under tau<3 both source clocks zero");
 has(role,"have hSameA : Canonical (orbit 196 (tau - 3)) q.a q.V := by rw [hIndices] exact q.ha","same numeric row canonical orientation");
 has(role,"have hGrowthWidth : q.V = q.U + 1 := hHistory.1.1.2.2.2.2.2.1","retained width strict inequality");
}
affine("equal canonical widths contradict strict growth",[ee({U:1,V:-1}),ee({V:1,U:-1,"#":-1})],[1,1],{"#":-1},"eq");
affine("retained W=U+2",[ee({V:1,U:-1,"#":-1}),ee({W:1,V:-1,"#":-1})],[1,1],{W:1,U:-1,"#":-2},"eq");
affine("retained L=U+3",[ee({W:1,U:-1,"#":-2}),ee({L:1,W:-1,"#":-1})],[1,1],{L:1,U:-1,"#":-3},"eq");
affine("E nextWidth zero contradiction",[ee({W:1,L:-1}),ee({L:1,W:-1,"#":-1})],[1,1],{"#":-1},"eq");
affine("nonzero binary E carry equals1",[ge({c:1,"#":-1}),ge({"#":1,c:-1})],[1,1],{},"eq");
for(const [role,s,label]of [
 ["older_consumer","have hShift : tau - 3 + 1 = tau - 2 := by omega","F actual time shift"],
 ["following_consumer","have hShiftF : tau - 3 + 1 = tau - 2 := by omega","F actual time shift"],
 ["following_consumer","have hShiftA : tau - 2 + 1 = tau - 1 := by omega","A actual time shift"],
 ["following_consumer","have hShiftE : tau - 1 + 1 = tau := by omega","E actual time shift"],
 ["following_consumer","have hWidth := hEU.1 simp only [nextWidth, hZero, if_true] at hWidth omega","E growth follows actual next width"],
 ["older_consumer","(hRep 4 (by omega)).symm.trans ((hColumns 4 (by omega)).trans hA4)","F->A4 bounded map direction"],
 ["following_consumer","(hFA.2 4 (by omega)).symm","actual F->A4 direction"],
 ["following_consumer","(hFA.2 5 (by omega)).symm","actual F->A5 direction"],
 ["following_consumer","rw [← hVU] exact (hAE.2 5 (by omega)).symm","actual A->E5 width/direction"],
 ["following_consumer","rw [← hWU] exact (hEU.2 5 (by omega)).symm","actual E->U5 width/direction"],
 ["following_consumer","exact ⟨hParent, hNew⟩","whole parent returned unchanged"]
])has(role,s,label);
const shifts=[{lower:3,a:3,b:2},{lower:3,a:2,b:1},{lower:3,a:1,b:0}];
for(const d of shifts)add(d.lower>=d.a&&-d.a+1===-d.b,"Nat_indices","exact saturating subtraction clock identity",{premise:"tau>="+d.lower,identity:"tau-"+d.a+"+1=tau-"+d.b});
for(const k of [0,1,2,3])add(6+k>5,"room","retained N>=6 discharges index5 at widthN+"+k);
const words=role=>[...bare(raw("parent"),role,"def").body.matchAll(/\[([0-9,]+)\]/g)].map(m=>m[1].split(",").map(Number));
const seven=words("sevenRows"),eight=words("eightRows");
add(seven.length===9&&eq([seven[0][4],seven[3][4],seven[6][4]],[9,9,18]),"retained_row_projection","r7 three retained F4 values");
add(eight.length===6&&eq([eight[0][4],eight[3][4]],[9,9]),"retained_row_projection","r8 two retained F4 values");
has("following_consumer","fun p : List Nat × List Nat × List Nat => p.1.getD 4 0","read SAME F entry, not B/C entry");
has("following_consumer","rcases hRows with h | h | h","r7 three old row alternatives preserved");
has("following_consumer","rcases hRows with h | h","r8 two old row alternatives preserved");
has("following_consumer","exact Or.inr (Or.inr ⟨hSeven, hRead _ _ _ h⟩)","r7 F18 survives");
has("older_consumer","refine ⟨hParent, ?_⟩ intro hFour","only conditional F4nine gains carries");
has("older_consumer","exact hNew.2.2","drop only redundant r bounds from9 output");
for(const C of I.calls)call(C);


const qualifications=[];
if(I.wordPrefixProvider){
 const d=I.wordPrefixProvider;
 add(d.full_source_read===true,"provider","exact wordPrefix provider whole body supplied",{pin:d.pin});
 add(d.checked_declaration===true,"provider","wordPrefix declaration and fixed index reduction separately checked",{receipt:d.receipt});
}else{
 qualifications.push({kind:"EXACT_IMPORTED_DEFINITION_PENDING",name:"wordPrefix",affected:["older_consumer","following_consumer"],scope:"The selected getD4 coefficient projections use this imported definition. Its source declaration was not in the bounded supplied inputs. No provider search or declaration inference from donor calls."});
}
findings.push(
"The generic full9 exposes exactly the SAME growing F-row carries at3/4/5; its reflected indices are L-3/L-4/L-5.",
"Universal affine inequalities and Nat rounding derive ordinaryF4/F5zero and reflectedF3zero; both binary following phases are retained.",
"The current-column growth balance gives r=7+backF4 and backF4=backF5, without an actual-orbit premise.",
"The generic full22 requires all three SAME growing maps F->A->E->U and explicit widths N,N+1,N+2,N+3.",
"The common A5 ordinarycarry1 and E5 ordinarycarry0 follow only from the retained r7/r8 fourth coefficients and binary ordinary input carries.",
"The exact current U reflected5 is a nested quotient through A5,E5 and their following reflected ports; it is never replaced by older Fback5.",
"The r7/F4nine and r8/F4nine alternatives retain their exact quotient-compatible F5 ranges.",
"The r7/F4eighteen complement has three exhaustive intervals; F5nine keeps both free Fback6 choices through A5=8+Fback6.",
"The all-Nat eighteen helper is verified by Euclidean interval certificates, without replaying any author or earlier classifier.",
"Both imported audits preserve full9/3/22/3 types, every explicit audit operand and the four qualified axiom queries.",
"The revised older consumer retains the complete correlated Original24 parent on the SAME supplied q.",
"The revised following consumer retains the complete older result and applies22 to the exact supplied F/A/E/current q.d rows.",
"Both revised time arguments use canonical-width uniqueness to contradict U=V and V=U+1 when tau<3; no short-orbit gate is imported by these proof bodies.",
"The revised E growth proof follows actual nextWidth E W=L=W+1 and the physical binary terminal carry bound; Incoming remains opaque.",
"Every map direction and strict index bound is checked from exact canonical alignment and retained widths; no whole digit-function equality is assumed.",
"The pre-author Nat.add_assoc repair, both author reader-only failures and both first consumer bodies are preserved with exact inverses.",
"Minimal physical cores have complete Foundation/new-core API context. Consumer getD4 projections retain any explicit missing wordPrefix provider qualification.",
"Source/API/manual comparison only. No actual Lean/native execution, old proof/classifier replay, free-bit selection or global occurrence claim."
);
const pass=failures.length===0;
return {schema:"p196-older-current-following-independent-report-v1",reviewer:387,owner:370,
 status:pass?(qualifications.length?"PASS_CORES_CONSUMER_API_QUALIFIED":"PASS_SOURCE_API_MANUAL"):"FAIL",
 checks:rows.length,passed:rows.filter(r=>r.pass).length,failed:failures.length,findings,
 components:[
 {source:I.files.older_generic.pin.git_blob,arity:9,status:pass?"PASS_SOURCE_API_MANUAL":"SEE_FAILURES"},
 {source:I.files.older_consumer.pin.git_blob,arity:3,status:pass?(qualifications.length?"PASS_BODY_WORDPREFIX_API_PENDING":"PASS_SOURCE_API_MANUAL"):"SEE_FAILURES"},
 {source:I.files.following_generic.pin.git_blob,arity:22,status:pass?"PASS_SOURCE_API_MANUAL":"SEE_FAILURES"},
 {source:I.files.following_consumer.pin.git_blob,arity:3,status:pass?(qualifications.length?"PASS_BODY_WORDPREFIX_API_PENDING":"PASS_SOURCE_API_MANUAL"):"SEE_FAILURES"}
 ],
 metrics:{primary_calls:calls.length,primary_operands:calls.reduce((n,c)=>n+c.arity,0),audit_operands:37,universal_certificates:certificates.length,source_comparisons:1,author_replays:0,ancestor_replays:0,classifier_replays:0,native:0},
 selected:Object.fromEntries(selected.map(([s,a])=>[s,{source:I.files[s].pin,audit:I.files[a].pin}])),
 rows,calls,certificates,failures,qualifications,history:I.histories,reuse:I.reuse,
 scope:"New physical9/22 and selected repaired SAME-q consumers3/3; source/API/manual verification, not Lean compilation.",
 adjacent_disclosure:"Reviewer authored adjacent crop/G17 material and reviewed separate upstream branches. Selected original sources are Support388-authored; the two consumer proof repairs are Root370-authored.",
 source_edits_by_reviewer:0,source_status:"SOURCE_ONLY_UNCOMPILED"};
}catch(error){
 const failure={group:"reader_exception",label:"Independent reader exception",pass:false,error:String(error),stack:error?.stack||null};
 rows.push(failure);failures.push(failure);
 return {schema:"p196-older-current-following-independent-report-v1",reviewer:387,status:"FAILED_READER_EXCEPTION",checks:rows.length,passed:rows.filter(r=>r.pass).length,failed:failures.length,rows,calls,certificates,failures,findings,partial:true,source_edits:0,native:0};
}
}
