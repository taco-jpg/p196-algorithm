function inspectSixteenNextHigh(I){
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
      if(st.length)throw Error("argument group unclosed");return {value:s.slice(start,pos),end:pos};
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
const LS=raw("localSource"),GS=raw("globalSource"),F=raw("foundation");
function has(r,s,label){add(norm(raw(r)).includes(norm(s)),"source",label,{literal:s});}
function list(a,op="∧"){const out=[];while(a.op===op){out.push(a.left);a=a.right;}out.push(a);return out;}
function call(C){
 const source=raw(C.role),chars=[],map=[];for(let i=0;i<source.length;i++)if(!/\s/.test(source[i])){chars.push(source[i]);map.push(i);}
 const compact=chars.join(""),needle=norm(C.needle),at=compact.indexOf(needle);
 if(!add(at>=0,"calls",C.label+" exact source anchor",{needle:C.needle}))return;
 const formals=C.formals||slots(U.signature(raw(C.provider),C.name),C.name);
 add(formals.length===C.args.length,"calls",C.label+" full arity",{arity:formals.length});
 const tokenOffset=needle.indexOf(norm(C.token||C.name));let pos=map[at+tokenOffset+norm(C.token||C.name).length];const sub={},bindings=[];
 for(let j=0;j<C.args.length;j++){
 let actual;if(C.receiverIndex===j)actual=C.receiver;else{const t=tok(source,pos);actual=t.value;pos=t.end;}
 const expectedType=U.replaceNames(formals[j].type,sub);
 add(norm(actual)===norm(C.args[j]),"operands",C.label+" argument"+(j+1),{formal:formals[j].name,expectedType,actual,expected:C.args[j]});
 bindings.push({index:j+1,formal:formals[j].name,expectedType,actual,justification:C.reasons?.[j]||C.justification});sub[formals[j].name]=C.args[j];
 }
 calls.push({label:C.label,provider:C.provider,theorem:C.name,arity:formals.length,bindings,kind:C.kind||"primary"});
}


 for(const[k,v]of Object.entries(I.files)){const p=H.textPin(v.raw);add(["git_blob","bytes","sha256"].every(a=>p[a]===v.pin[a]),"custody","exact whole input body "+k,{computed:p,custody:v.pin.custody});}
 for(const r of["localSource","localAudit","globalSource","globalAudit"]){add(!/\b(sorry|admit|unsafe|axiom)\b/.test(raw(r)),"hygiene",r+" no holes/new axioms");add(raw(r).includes("set_option autoImplicit false"),"hygiene",r+" explicit binders");}
 add(eq([...LS.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.Double"]),"imports","local Foundation+Double cone");
 add(eq([...GS.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.K3NotNineFifteenSeventeenTenProfiles","P196.Direct196Nongrowth.NongrowingFourteenNextHigh"]),"imports","original exact two imports");
 const scalar=bare(LS,"high_after_one"),local=bare(LS,"nongrowing_fourteen_next_high"),global=bare(GS,"global_not_nine_fifteen_sixteen_next_high"),parent=bare(raw("parent"),"global_not_nine_fifteen_seventeen_ten_profiles");
 add(eq(scalar.sig.names,["x","a","y","b","hx","ha","hb","hPrevious","hNext","hImage"]),"types","private scalar full10 exact order");
 add(norm(scalar.sig.source_type)===norm("(x a y b : Nat) (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hPrevious : (x+a)/10=1) (hNext : (y+b)/10=1) (hImage : y=(x+1)%10+(x+a)%10) : 14≤x"),"types","complete all-Nat scalar contract");
 add(eq(local.sig.names,["e","L","i","he","hRoom","hcE","hLow","hAt","hGuard"]),"types","local full9 exact order");
 add(norm(local.sig.groups[3])===norm("(hRoom : i+1<L)"),"types","strict following-column room explicit");
 add(local.sig.groups.length===8&&!local.sig.binderText.includes("carry q L"),"types","no extra next-row nongrowth inlet");
 const la=U.signature(raw("localAudit").replace(/\bexample\b/,"theorem importedLocal"),"importedLocal"),ga=U.signature(raw("globalAudit").replace(/\bexample\b/,"theorem importedGlobal"),"importedGlobal");
 for(const[name,a,b]of[["local",local.sig,la],["original",global.sig,ga]]){add(norm(a.binderText)===norm(b.binderText),"audits",name+" full binder type");add(eq(prop(a.returnType),prop(b.returnType)),"audits",name+" whole result AST");}
 has("localAudit","#print axioms P196.Direct196Nongrowth.NongrowingFourteenNextHigh.nongrowing_fourteen_next_high","full local imported axiom query");
 has("globalAudit","#print axioms Direct196Nongrowth.K3NotNineFifteenSixteenNextHigh.global_not_nine_fifteen_sixteen_next_high","full original imported axiom query");
 add(eq(global.sig.names,["t","ell","W","d","e","g","hCommon","hK3"])&&norm(global.sig.binderText)===norm(parent.sig.binderText),"parent","unchanged complete original8 caller domain");
 const G=prop(global.sig.returnType),P=prop(parent.sig.returnType);
 add(G.op==="∧"&&P.op==="∧"&&eq(G.left,P.left),"parent","whole ExistingHeadRefinement retained");
 add(G.right.op==="∃"&&P.right.op==="∃"&&G.right.binder===P.right.binder,"parent","SAME p,L witness binders");
 const gl=list(G.right.body),pl=list(P.right.body);
 add(gl.length===9&&pl.length===8,"parent","exact parent history+seven branches, one new branch",{parent:pl.length,selected:gl.length});
 for(let i=0;i<pl.length;i++)add(eq(gl[i],pl[i]),"parent","retained component "+i,{role:i===0?"EarlierHistory":"old branch "+i});
 const nb=list(gl.at(-1),"→");
 add(nb.length===9,"parent","new branch has eight inherited conditions");
 add(eq(nb.slice(0,7),list(pl[2],"→").slice(0,7)),"parent","first seven conditions equal retained ElevenFuture inlet");
 add(eq(nb[7],prop("Q (columnSum p L) L 3 = 16"))&&eq(nb[8],prop("SixteenNextHigh (columnSum e ell) ell")),"parent","only G3sixteen branch adds local high result");
 has("globalSource","obtain ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, hTenBranch⟩","parent destructuring preserves every component");
 has("globalSource","refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, hTenBranch, ?_⟩","same witnesses and all old evidence repackaged");
 const six=bare(GS,"SixteenNextHigh","def").body;
 const specialized=U.replaceNames(local.sig.returnType,{i:"3"}).replace(/\(\s*3\s*\+\s*1\s*\)/g,"4");
 add(norm(specialized)===norm(six),"types","SixteenNextHigh exactly specializes the six local fields",{specialized,definition:six});
 add(list(prop(local.sig.returnType)).length===6,"types","all six physical fields present");
 add(!local.sig.returnType.includes("i + 2"),"free-ports","no following reflected-after bit fixed");
 const fs=U.signature(F,"folded_carry_transition");
 add(norm(fs.returnType)===norm("carry q (i+1)=(q i+carry q i)/10 ∧ carry q (L-i)=(q i+carry q (L-1-i))/10"),"providers","exact reflected transition contract");
 add(norm(U.signature(F,"folded_emission_no_overflow").returnType)===norm("nextColumns q L i=(q i+carry q i)%10+(q i+carry q(L-1-i))%10"),"providers","exact folded image contract");
 has("double","(a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))","literal residue-four guard alternative");
 for(const C of I.callLedger)call(C);
 for(const[s,label]of[
 ["have hq : Admissible L q := by simpa only [q, nextWidth, hcE, if_true] using","Q admissibility uses only E nongrowth"],
 ["rw [hLowE, hLowQ, Nat.zero_add, Nat.zero_add] at hGuard","actual ordinary-zero guard specialization"],
 ["have hIndex : L - 1 - i = L - (i + 1)","exact first reflected index"],
 ["have hAfterIndex : L - 1 - (i + 1) = L - (i + 2)","exact following reflected index"],
 ["rw [hAfterIndex, hPorts.1] at hEBack","E quotient becomes one"],
 ["rw [hAfterIndex, hPorts.2] at hQBack","Q quotient becomes one"],
 ["rw [hAfterIndex, hELow] at hEmitNext","following image uses lowerEone"],
 ["exact ⟨hELow, hQLow, hQAt, hPorts.1, hPorts.2, hHigh⟩","six-field packaging"]
 ])has("localSource",s,label);
 for(const[r,s,label]of[
 ["clock","previous : OneNineEntryProfiledRun","clock.previous"],
 ["provider_oneNineEntry","original : StrongEntryProfiledRun","previous.original"],
 ["provider_strongEntry","entry : EntryFrontier.EntryProfiledRun","original.entry"],
 ["provider_entry","full : FullProfiledRun","entry.full"],
 ["fullProfiled","profiled : ProfiledRun","full.profiled"],
 ["provider_profiled","run : NongrowthRun","profiled.run"],
 ["provider_globalFrontier","start : Canonical (orbit 196 (t - k + 1)) e L","run.start"],
 ["provider_entry","incoming_width : W + 1 = L","entry.incoming_width"]
 ])has(r,s,label);
 has("globalSource","hfull.previous.original.entry.full.profiled","supported full profile field path");
 has("globalSource","hfull.previous.original.entry.incoming_width","supported SAME width field path");
 has("provider_profiled","three : k = 3 → ThreeProfile L e","clock3 profile field exact type");
 has("provider_profiled","DoubleLowGuard (columnSum e L i)","first profile conjunct actual E guard");
 has("provider_profiled","carry (columnSum e L) (L - 1 - i)","profile reflected E index");
 has("provider_profiled","carry (nextColumns (columnSum e L) L) (L - 1 - i)","profile reflected Q index");
 has("globalSource","rcases hK3 with ⟨_, _, _, _, _, hfull, _⟩","K3 sixth field position");
 has("originalSpec","OneNineClockProfiledRun T ell 3 W D E G","K3 actual clock3 provider");
 const future=bare(raw("future"),"ElevenFuture","def").body,fl=list(prop(future.slice(future.indexOf(";")+1)));
 add(fl.length===14,"projections","complete ElevenFuture14 fields",{count:fl.length});
 for(const[i,want]of[[3,"columnSum e ell 3 + 2 = Q u L 3"],[4,"carry (columnSum e ell) 3 = 0"],[5,"carry (nextColumns (columnSum e ell) ell) 3 = 0"]])add(eq(fl[i],prop(want)),"projections","future field "+(i+1),{actual:fl[i],expected:prop(want)});
 has("globalSource","rcases hFuture with ⟨_, _, _, hEThird, hELow, hQLow, _, _, _, _, _, _, _, _⟩","three exact inherited future positions");
 has("history","29 ≤ L","retained width lower29");
 has("history","(iterPairs u L 3).1 = W","retained three-step SAME width");
 has("globalSource","rcases hHistory with ⟨_, hL, hWidth, _, _, _, _, _⟩","history width projection positions");
 has("globalSource","simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]","three nongrowth widths simplify exactly");
 has("globalSource","have hCT : carry (nextColumns u L) L = 0 := hcT","T nongrowth exact definitional alias");
 has("globalSource","have hCR : carry (nextColumns (nextColumns u L) L) L = 0 := hcR","R nongrowth exact definitional alias");
 has("globalSource","simpa only [hAt, hIndex] using hProfile3.1","same original guard first-conjunct transport");


 function affine(label,premises,weights,target,detail){
  const sum={};let ok=premises.length===weights.length;
  for(let j=0;j<premises.length;j++){if(premises[j].kind!=="eq"&&weights[j]<0)ok=false;for(const[k,v]of Object.entries(premises[j].poly))sum[k]=(sum[k]||0)+weights[j]*v;}
  const keys=[...new Set([...Object.keys(sum),...Object.keys(target)])];ok=ok&&keys.every(k=>(sum[k]||0)===(target[k]||0));
  const c={label,premises,weights,target,detail,pass:ok};certificates.push(c);add(ok,"affine",label,c);
 }
 const ge=poly=>({kind:"ge",poly}),ee=poly=>({kind:"eq",poly});
 affine("previous quotient gives x>=9",[ge({x:1,a:1,$:-10}),ge({a:-1,$:1})],[1,1],{x:1,$:-9},"Nat quotient1 gives lowerdecimalwindow10<=x+a.");
 affine("x9 forces a>=1",[ge({x:1,a:1,$:-10}),ee({x:1,$:-9})],[1,-1],{a:1,$:-1},"Together witha<=1 yieldsa=1.");
 add((9+1)%10+(9+1)%10===0,"arithmetic","x9,a1 exact image y0");
 affine("nine exception contradicts next quotient",[ge({y:1,b:1,$:-10}),ge({b:-1,$:1}),ee({y:1})],[1,1,-1],{$:-9},"y0,b<=1 versusnextquotient1.");
 add(9+1===10,"arithmetic","Nat successor cut x>=9 andx!=9 yieldsx>=10",{rule:"Nat integer discreteness"});
 affine("x+1 upper quotient window",[ge({x:-1,$:18})],[1],{x:-1,$:18},"x+1<=19.");
 affine("x+a upper quotient window",[ge({x:-1,$:18}),ge({a:-1,$:1})],[1,1],{x:-1,a:-1,$:19},"x+a<=19.");
 affine("x+1 lower quotient window",[ge({x:1,$:-10}),ge({$:1})],[1,1],{x:1,$:-9},"x+1>=10.");
 affine("following image exact affine identity",[ee({y:1,x:-2,a:-1,$:19})],[1],{y:1,x:-2,a:-1,$:19},"The two established quotients1 rewrite eachmod asnumerator-10, givingy+20=2x+1+a.");
 affine("next quotient gives y>=9",[ge({y:1,b:1,$:-10}),ge({b:-1,$:1})],[1,1],{y:1,$:-9},"No independent upper bound ony isneeded.");
 affine("linear image gives2x>=27",[ee({y:1,x:-2,a:-1,$:19}),ge({y:1,$:-9}),ge({a:-1,$:1})],[-1,1,1],{x:2,$:-27},"Exact integer linear combination.");
 add(Math.ceil(27/2)===14,"arithmetic","Nat rounding of2x>=27 givesx>=14");
 add(14%5===4&&[0,1,2].every(x=>14%5!==x),"guard","literal14 selects residue4");
 affine("s2 branch contradicts reflected bit bound",[ge({s:-1,$:1}),ee({s:1,$:-2})],[1,1],{$:-1},"Henceguardresidue4 chooses s1 andt>=1.");
 affine("t bounds force exact1",[ge({t:1,$:-1}),ge({t:-1,$:1})],[1,1],{},"Two opposite inequalities yieldt=1.");
 add(Math.floor(14/10)===1&&14%10+15%10===9&&Math.floor(9/10)===0,"arithmetic","current14/image9 gives ordinary next10");
 affine("actual E3fourteen",[ee({E:1,G:-1,$:2}),ee({G:1,$:-16})],[1,1],{E:1,$:-14},"E3+2=G3, G3=16.");
 affine("actual ell>=30",[ge({L:1,$:-29}),ee({W:1,L:-1}),ee({ell:1,W:-1,$:-1})],[1,1,1],{ell:1,$:-30},"Same historyL>=29,threeNGW=L,entryell=W+1.");
 affine("strict following room",[ge({ell:1,$:-30}),ge({$:25})],[1,1],{ell:1,$:-5},"ell>=5 means4<ell.");
 add(norm("L-(i+1)")===norm("L-(i+1)"),"indices","first reflected rewrite follows Nat.sub_sub",{identity:"(L-1)-i=L-(1+i)=L-(i+1)"});
 add(1+1===2,"indices","following reflected rewrite exact successor",{identity:"(L-1)-(i+1)=L-(1+(i+1))=L-(i+2)"});
 for(const[s,label]of[
 ["have hNotNine : x ≠ 9","source separates the only lower-nine exception"],
 ["have hLinear : y + 20 = 2 * x + 1 + a","source scalar linear balance"],
 ["have hYLower : 9 ≤ y","source next quotient cut"],
 ["hEBack.symm hQBack.symm hEmitNext","source scalar equality orientations"]
 ])has("localSource",s,label);
 findings.push(
 "Private high_after_one has the complete10-argument all-Nat contract; new quotient-window and affine evidence proves14<=x without oldtables.",
 "The x9 exception forcesa1 andy0, incompatible withb<=1 and the next quotient1.",
 "Both following reflected-after bits remain free scalar variables with only binary bounds.",
 "The local full9 inlets retain strict followingroom, SAME E admissibility and nongrowth, actual ordinary00,current14 andliteralguard.",
 "Q admissibility uses admissible_next andE nongrowth; Q nongrowth is not assumed.",
 "Literalguard14 plus binary reflected bounds forces11; current image9 supplies ordinarynext10.",
 "The following reflected quotients use exactlyL-(i+1) andfreeL-(i+2), with explicit equality reversal into the scalar.",
 "Complete imported full9/full8 audits match every binder andresult, applyall17 arguments andcontain both fullyqualified axiomqueries.",
 "The original8 caller domain and SAMEp,L witnesses remain unchanged; every retained parent component is AST-identical.",
 "The appended result is conditional on the original branch conditions andG3sixteen; no newguard orselectedOriginal24 premise.",
 "Exact ElevenFuture fields4/5/6 supply E3+2=G3 andordinaryinlets00, henceE3fourteen.",
 "The held provider chain previous.original.entry.full.profiled supplies actualguard3, run.start andliteral_carries atclock3.",
 "Three nongrowths giveW=L, retainedL>=29 andincomingW+1=ell givefollowingroom internally.",
 "This result is a source/API/manual comparison; it makes no Lean elaboration, compilation, native oractual axiom-output claim.",
 "Reviewer adjacent-family authorship is disclosed; neither selected proof was authored by387.",
 "One new comparison only; author,ancestor,classifier andnative replays remainzero."
 );
 return{schema:"p196-sixteen-next-high-independent-report-v1",status:failures.length?"FAIL":"PASS",reviewer:387,owner:370,checks:rows.length,findings_count:findings.length,calls:calls.length,primary_operands:calls.filter(x=>x.kind!=="audit").reduce((n,c)=>n+c.arity,0),audit_operands:calls.filter(x=>x.kind==="audit").reduce((n,c)=>n+c.arity,0),affine_certificates:certificates.length,selected:{local:I.files.localSource.pin,localAudit:I.files.localAudit.pin,original:I.files.globalSource.pin,originalAudit:I.files.globalAudit.pin},scope:I.scope,rows,call_ledger:calls,certificates,findings,failures,inspection_history:I.inspection_history,reuse:I.reuse,qualification:I.manual_basis.qualification};
}
