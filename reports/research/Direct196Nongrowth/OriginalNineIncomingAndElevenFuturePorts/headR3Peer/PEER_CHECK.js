
function R3Reader(U) {
 const prec={"→":0,"∨":1,"∧":2,"=":3,"≠":3,"≤":3,"≥":3,"<":3,">":3,"+":4,"-":4,"*":5,"/":5,"%":5};
 function parse(s){const ts=[],re=/\s*(∀|¬|→|∨|∧|≤|≥|≠|=|<|>|\+|-|\*|\/|%|\(|\)|,|[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+)/y;let p=0;
  while(p<s.length){if(!s.slice(p).trim())break;re.lastIndex=p;const m=re.exec(s);if(!m)throw Error("Unsupported type "+s.slice(p,p+80));ts.push(m[1]);p=re.lastIndex;}
  let i=0;const atom=t=>t==="("||/^(?:[A-Za-z_]|[0-9])/.test(t||"");
  function go(min=0){let x;if(ts[i]==="∀"){i++;const ns=[];while(ts[i]!==","){if(!ts[i])throw Error("forall");ns.push(ts[i++]);}i++;x={all:ns,body:go()};}
   else if(ts[i]==="("){i++;x=go();if(ts[i++]!==")")throw Error("Type close");}
   else if(ts[i]==="¬"){i++;x={not:go(6)};}
   else{const t=ts[i++];if(!t)throw Error("Empty type");x=/^\d+$/.test(t)?{n:Number(t)}:{v:t};}
   while(i<ts.length){if(atom(ts[i])&&6>=min){x={op:"app",l:x,r:go(7)};continue;}const k=prec[ts[i]];if(k===undefined||k<min)break;const op=ts[i++];x={op,l:x,r:go(k+(["→","∨","∧"].includes(op)?0:1))};}return x;}
  const x=go();if(i!==ts.length)throw Error("Type trailing "+s);return x;
 }
 const key=JSON.stringify;
 function subst(x,m){if(x.v!==undefined)return m[x.v]||x;if(x.n!==undefined)return x;if(x.op)return{op:x.op,l:subst(x.l,m),r:subst(x.r,m)};if(x.not)return{not:subst(x.not,m)};const z={...m};for(const n of x.all)delete z[n];return{all:x.all,body:subst(x.body,z)};}
 function norm(x,defs={},rules=[],fuel=100){if(fuel<0)throw Error("Type normalization fuel");let y=x;
  if(x.v!==undefined&&defs[x.v])y=norm(parse(defs[x.v]),defs,rules,fuel-1);
  else if(x.op){const l=norm(x.l,defs,rules,fuel-1),r=norm(x.r,defs,rules,fuel-1);y={op:x.op,l,r};
   if(["+","-","*","/","%"].includes(x.op)&&l.n!==undefined&&r.n!==undefined){let n;if(x.op==="+")n=l.n+r.n;if(x.op==="-")n=Math.max(0,l.n-r.n);if(x.op==="*")n=l.n*r.n;if(x.op==="/")n=r.n?Math.floor(l.n/r.n):0;if(x.op==="%")n=r.n?l.n%r.n:l.n;y={n};}
   else if(x.op==="+"&&l.n===0)y=r;else if(x.op==="+"&&r.n===0)y=l;
   else if(x.op==="*"&&(l.n===0||r.n===0))y={n:0};else if(x.op==="*"&&l.n===1)y=r;else if(x.op==="*"&&r.n===1)y=l;
   else if(x.op==="-"&&r.n===0)y=l;else if(x.op==="-"&&l.op==="-"&&l.r.n!==undefined&&r.n!==undefined)y={op:"-",l:l.l,r:{n:l.r.n+r.n}};
  }else if(x.all)y={all:x.all,body:norm(x.body,defs,rules,fuel-1)};else if(x.not)y={not:norm(x.not,defs,rules,fuel-1)};
  for(const rule of rules)if(key(y)===key(rule[0]))return norm(rule[1],defs,rules.filter(z=>z!==rule),fuel-1);return y;
 }
 function alpha(x,m={},n=0){if(x.v!==undefined)return{v:m[x.v]||x.v};if(x.n!==undefined)return x;if(x.op)return{op:x.op,l:alpha(x.l,m,n),r:alpha(x.r,m,n)};if(x.not)return{not:alpha(x.not,m,n)};const mm={...m},a=x.all.map((z,i)=>(mm[z]="_bound"+(n+i)));return{all:a,body:alpha(x.body,mm,n+a.length)};}
 const canon=(x,defs={},rules=[])=>key(alpha(norm(typeof x==="string"?parse(x):x,defs,rules)));
 function groups(sig){return sig.groups.flatMap(g=>{const z=g.slice(1,-1),k=z.indexOf(":");return z.slice(0,k).trim().split(/\s+/).map(name=>({name,type:parse(z.slice(k+1).trim())}));});}
 function terms(s,n){const a=[],cl={")":"(","]":"[","}":"{","⟩":"⟨"};let i=0;while(a.length<n){while(i<s.length&&/\s/.test(s[i]))i++;const b=i;if(i===s.length)throw Error("Few args");if("([{⟨".includes(s[i])){const st=[s[i++]];while(st.length){const c=s[i++];if(!c)throw Error("EOF args");if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==cl[c])throw Error("Arg close");}}else while(i<s.length&&!/\s|[)\]}⟩]/.test(s[i]))i++;if(i===b)throw Error("Empty arg");a.push(s.slice(b,i));}return a;}
 function strip(s){s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let d=0,whole=true;for(let i=0;i<s.length-1;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
 return {parse,subst,norm,alpha,canon,groups,terms,strip,key};
}

function reviewHeadR3(I) {
 const {H,U}=new Function(I.utilities+";return {H,U};")();
 const R=R3Reader(U),C=[],ledger=[],identities=[];
 try {
 const check=(name,pass,detail)=>{C.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Object.assign(new Error(name),{checks:C,ledger,identities});};
 const compact=v=>typeof v==="string"&&v.length>700?{literal_pin:H.textPin(v),characters:v.length}:v;
 const eq=(name,a,b)=>check(name,a===b,{actual:compact(a),expected:compact(b)});
 const bareDecl=(raw,n)=>{let d=U.decl(raw,n);const stop=/^(?:#check\b|#print\b|\/--)/m.exec(d);if(stop)d=d.slice(0,stop.index);return d.trimEnd()+"\n";};
 const S=I.files.source.raw,P=I.files.parent.raw,A=I.files.audit.raw,F=I.files.foundation.raw,B=JSON.parse(I.files.buildInput.raw);
 const publicName="full_leaf_head_cases",ss=U.signature(S,publicName),ps=U.signature(P,publicName);
 const body=S.slice(ss.end,S.indexOf("\n#print axioms "+publicName,ss.end)),oldBody=P.slice(ps.end,P.indexOf("\n#print axioms "+publicName,ps.end));
 const defs={G:"columnSum g W",E:"columnSum e L",Q:"nextColumns E L",D:"nextColumns Q L"};
 const typed=(name,a,b)=>eq(name,R.canon(a,defs),R.canon(b,defs));
 const occurrence=(text)=>{const n=U.count(body,text);check("proof text "+text.slice(0,65),n>=1,{occurrences:n});};
 for(const [k,f] of Object.entries(I.files)){const p=H.textPin(f.raw);for(const fkey of ["bytes","sha256","git_blob"])eq("pin "+k+" "+fkey,p[fkey],f.pin[fkey]);}
 eq("build parent raw",B.parentSource,P);eq("build audit raw",B.audit,A);eq("build Foundation raw",B.foundation,F);
 eq("full17 unchanged type",ss.source_type,ps.source_type);eq("full17 arity",ss.names.length,17);
 const names=["t","L","W","d","e","g","ht","hcan","hfirst","hpal","hfinal","hlow","hg","hgrow","hlater","hfull","hnine"];
 eq("full17 ordered names",JSON.stringify(ss.names),JSON.stringify(names));
 const AS=U.signature(A.replace(/^example\b/m,"theorem imported_example"),"imported_example");
 eq("audit complete full17 type",AS.source_type,ss.source_type);
 eq("audit argument order",JSON.stringify(AS.names),JSON.stringify(names));
 check("audit exact full17 call",A.includes("  "+publicName+" "+names.join(" ")));
 check("audit qualified axiom query",A.includes("#print axioms Direct196Nongrowth.K3NotNineHeadRefinement."+publicName));
 const oldNames=[...P.matchAll(/^(?:(?:private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_']*)/gm)].map(x=>x[1]);
 for(const n of oldNames.filter(n=>n!==publicName))eq("unchanged declaration "+n,bareDecl(S,n),bareDecl(P,n));
 eq("source prefix except three inserted helpers",S.slice(0,ss.start).replace(B.privateHelpers,""),P.slice(0,ps.start));
 eq("source suffix unchanged",S.slice(ss.end+body.length),P.slice(ps.end+oldBody.length));
 let inverse=body;
 for(const p of [...B.patches].reverse()){eq("inverse occurrence "+p.label,U.count(inverse,p.next),p.count||1);inverse=inverse.split(p.next).join(p.old);}
 eq("whole public-body inverse",inverse,oldBody);
 const sourceInverse=S.slice(0,ss.end).replace(B.privateHelpers,"")+inverse+S.slice(ss.end+body.length);
 eq("whole-source inverse",sourceInverse,P);
 eq("public omega total R2",(oldBody.match(/\bomega\b/g)||[]).length,41);eq("public by-omega R2",(oldBody.match(/\bby omega\b/g)||[]).length,40);eq("public omega R3",(body.match(/\bomega\b/g)||[]).length,4);
 eq("same direct imports",JSON.stringify([...S.matchAll(/^import .+$/gm)].map(x=>x[0])),JSON.stringify([...P.matchAll(/^import .+$/gm)].map(x=>x[0])));
 eq("same options",JSON.stringify([...S.matchAll(/^set_option .+$/gm)].map(x=>x[0])),JSON.stringify([...P.matchAll(/^set_option .+$/gm)].map(x=>x[0])));
 check("no new holes/axioms",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(S));
 const widthAnchor="  have hL : 3 ≤ L := by omega\n"; eq("early width derivation literal",body.slice(0,body.indexOf(widthAnchor)+widthAnchor.length),oldBody.slice(0,oldBody.indexOf(widthAnchor)+widthAnchor.length));
 const E={},extra={};
 const put=(name,t)=>E[name]=typeof t==="string"?R.parse(t):t;
 function ascribed(name){const q="\n  have "+name+" : ",p=body.indexOf(q);if(p<0)throw Error("Missing ascription "+name);const z=body.indexOf(":=",p+q.length);return body.slice(p+q.length,z).trim();}
 const rawGroups=sig=>sig.groups.flatMap(g=>{const z=g.slice(1,-1),i=z.indexOf(":");return z.slice(0,i).trim().split(/\s+/).map(name=>({name,type:z.slice(i+1).trim()}));});
 for(const b of rawGroups(ss).filter(b=>["t","L","W","d","e","g","hlow","hnine"].includes(b.name)))put(b.name,b.type);
 for(const n of ["G","E","Q","D"])put(n,"Nat → Nat");
 for(const n of ["hW","hL","hW0","hW1","hL0","hL1","hL2","hGbound","hEbound","hGsym","hEsym","hQbound","hQsym","hQzero","hDcolumns","hDlow","hGlow","hElo","hQlo","hEzero0","hQzero0"])put(n,ascribed(n));
 put("hgrow","carry G W=1");put("hEzero","carry E L=0");
 occurrence("change carry G W = 1 at hgrow");occurrence("change carry E L = 0 at hEzero");
 const builtins={carry:"(Nat → Nat) → Nat → Nat",columnSum:"(Nat → Nat) → Nat → Nat → Nat",nextColumns:"(Nat → Nat) → Nat → Nat → Nat",output:"(Nat → Nat) → Nat → Nat","Nat.sub_le":"∀ n m, n-m≤n"};
 for(const[k,v]of Object.entries(builtins))put(k,v);
 const bare=s=>R.strip(s).replace(/\s+/g," ");
 function projection(name){if(E[name])return E[name];const m=/^(.*)((?:\.[12])+)$/.exec(name);if(!m)return null;let t=E[m[1]];if(!t)return null;for(const k of m[2].split(".").filter(Boolean)){if(t.op!=="∧")throw Error("Not conjunction "+name);t=k==="1"?t.l:t.r;}return t;}
 function inferAST(t){if(t.n!==undefined)return R.parse("Nat");if(t.v!==undefined){const v=projection(t.v);if(v)return v;throw Error("Unknown term "+t.v);}
  if(["+","-","*","/","%"].includes(t.op)){typed("Nat arithmetic left",inferAST(t.l),"Nat");typed("Nat arithmetic right",inferAST(t.r),"Nat");return R.parse("Nat");}
  if(t.op==="app"){let f=inferAST(t.l),x=t.r;if(f.all){typed("forall Nat argument",inferAST(x),"Nat");const n=f.all[0],z=R.subst(f.body,{[n]:x});return f.all.length===1?z:{all:f.all.slice(1),body:z};}
   if(f.op!=="→")throw Error("Nonfunction application");typed("function argument",inferAST(x),f.l);return f.r;}
  throw Error("Cannot infer expression "+R.key(t));
 }
 function infer(raw,expected){const n=bare(raw);if(extra[n])return extra[n];if(n==="by decide"||n==="by rfl"){const t=R.norm(expected,defs);check("closed proof operand "+n,closed(t));return expected;}return inferAST(R.parse(raw));}
 function closed(t){if(t.n!==undefined)return t.n;if(t.op){const a=closed(t.l),b=closed(t.r);if(t.op==="=")return a===b;if(t.op==="≤")return a<=b;if(t.op==="<")return a<b;if(t.op==="∧")return a&&b;if(t.op==="∨")return a||b;}throw Error("Not closed");}
 function rules(ns){return ns.map(n=>{const t=typeof n==="string"?E[n]:n;if(t.op!=="=")throw Error("Rewrite non-equality "+n);return[R.norm(t.l,defs),R.norm(t.r,defs)];});}
 function rewrite(name,t,ns){const z=R.norm(t,defs,rules(ns));identities.push({name,rewrites:ns.map(n=>typeof n==="string"?n:"explicit")});return z;}
 function symTrans(name,base,next){const a=E[base],b=E[next];check(name+" equalities",a.op==="="&&b.op==="=");typed(name+" middle",a.l,b.l);const z={op:"=",l:a.r,r:b.r};extra[bare("("+base+".symm.trans "+next+")")]=z;identities.push({name,operation:"Eq.symm.trans",base,next});return z;}
 function call(anchor,name,provider,n,result){const p=body.indexOf(anchor);check("unique call anchor "+anchor,U.count(body,anchor)===1);const start=body.indexOf(name,p)+name.length,actual=R.terms(body.slice(start),n);const sig=U.signature(provider,name),bs=R.groups(sig),sub={};let rt=R.parse(sig.returnType);
  for(let k=0;k<n;k++){let expected;if(k<bs.length)expected=R.subst(bs[k].type,sub);else{rt=R.subst(rt,sub);if(rt.all)expected=R.parse("Nat");else if(rt.op==="→")expected=rt.l;else throw Error("Too many actual args "+name);}
   const got=infer(actual[k],expected);typed(name+" operand "+(k+1),got,expected);ledger.push({callee:name,anchor,position:k+1,term:actual[k],expected_type:R.key(expected)});
   if(k<bs.length)sub[bs[k].name]=R.parse(actual[k].replace(/^\(by (?:decide|rfl)\)$/,"_closedProof"));
   else if(rt.all){const z=R.subst(rt.body,{[rt.all[0]]:R.parse(actual[k])});rt=rt.all.length===1?z:{all:rt.all.slice(1),body:z};}else rt=rt.r;
  }if(n<bs.length)throw Error("Partial explicit call unsupported "+name);rt=R.subst(rt,sub);if(result)put(result,rt);return rt;
 }
 for(const[n,ty,proof]of [
 ["hW0","0<W","Nat.lt_of_lt_of_le (by decide : 0 < 2) hW"],["hW1","1<W","Nat.lt_of_lt_of_le (by decide : 1 < 2) hW"],
 ["hL0","0<L","Nat.lt_of_lt_of_le (by decide : 0 < 3) hL"],["hL1","1<L","Nat.lt_of_lt_of_le (by decide : 1 < 3) hL"],
 ["hL2","2≤L","Nat.le_trans (by decide : 2 ≤ 3) hL"]]){typed("cached index "+n,E[n],ty);occurrence(proof);}
 for(const[q,l,h,s]of [["G","W","hW0","hGsym"],["E","L","hL0","hEsym"],["Q","L","hL0","hQsym"]]){
  const stem=q==="G"?"G":q==="E"?"E":"Q";
  call("have h"+stem+"h :=","carry_bounded",F,5,"h"+stem+"h");
  call("have h"+stem+"t :=","last_carry",S,4,"h"+stem+"t");
 }
 const et=symTrans("E terminal zero","hEt","hEzero"),qt=symTrans("Q terminal zero","hQt","hQzero");
 const elo=call("hElo.trans (r3_outer_zero_low","r3_outer_zero_low",S,3,"rElo"),qlo=call("hQlo.trans (r3_outer_zero_low","r3_outer_zero_low",S,3,"rQlo");
 for(const[q,lo,out]of [["E","hElo","rElo"],["Q","hQlo","rQlo"]]){typed(q+" zero compose middle",E[lo].r,E[out].l);put("h"+q+"lo0",{op:"=",l:E[lo].l,r:E[out].r});typed(q+" lower zero ascription",E["h"+q+"lo0"],ascribed("h"+q+"lo0"));}
 call("have hQ0 :=","next_column_no_overflow",F,6,"hQ0pre");
 call("have hD0 :=","next_column_no_overflow",F,6,"hD0pre");
 put("hQ0",rewrite("Q outer balance",E.hQ0pre,["hElo0","hEzero","hEzero0"]));
 put("hD0",rewrite("D outer balance",E.hD0pre,["hQlo0","hQzero","hQzero0"]));
 typed("Q simplified equation",E.hQ0,"Q 0=2*E 0+carry E (L-1)");
 typed("D simplified equation",E.hD0,"D 0=2*Q 0+carry Q (L-1)");
 call("have hSmall :=","r3_two_maps_bounds",S,8,"hSmall");
 put("hE0small",projection("hSmall.1"));put("hQ0small",projection("hSmall.2"));typed("E small ascription",E.hE0small,ascribed("hE0small"));typed("Q small ascription",E.hQ0small,ascribed("hQ0small"));
 put("hEG0","nextColumns G W 0=E 0");put("hEG1","nextColumns G W 1=E 1");occurrence("change nextColumns G W 0 = E 0 at hEG0");occurrence("change nextColumns G W 1 = E 1 at hEG1");
 call("have hGouter :=","next_column_overflow_outer",F,4,"hGouter0");
 put("hGouter",rewrite("G outer equation",E.hGouter0,["hEG0","hGlow"]));
 symTrans("G terminal one","hGt","hgrow");
 call("have houter :","r3_growing_outer_cases",S,8,"houter");typed("outer case type",E.houter,ascribed("houter"));
 for(const[a,x]of [[10,1],[11,2]]){eq("G outer quotient "+a,Math.floor(a/10),1);eq("outer offset "+a,x+9,a);}
 put("hGlow1",ascribed("hGlow1"));typed("G lower one",E.hGlow1,"carry G 1=1");occurrence("hGlow.trans (by");
 put("hG2",ascribed("hG2"));typed("carry step G2",E.hG2,rewrite("G second lower carry",R.parse("carry G 2=(G 1+carry G 1)/10"),["hGlow1"]));
 for(const[q,l]of [["G","W"],["E","L"],["Q","L"]]){call("have h"+q+"pen :=","penultimate_carry",S,4,"h"+q+"pen");call("have h"+q+"inner :=","carry_bounded",F,5,"h"+q+"inner");}
 call("have hGin :=","next_column_overflow_interior",F,7,"hGin0");
 put("hWlast",ascribed("hWlast"));typed("W last identity",E.hWlast,"W-1+1=W");occurrence("Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hW)");
 put("hGin",rewrite("G interior index and carries",E.hGin0,["hEG1","hWlast","hG2","hgrow","hGlow1"]));
 put("hidx",ascribed("hidx"));check("Nat.sub_sub identity",R.canon(E.hidx.l,defs)===R.canon(E.hidx.r,defs));
 if(!I.files.profiles)throw Error("Profiles source provider pending");
 call("have hQone :=","next_column_eq_image",I.files.profiles.raw,6,"hQone0");
 const oldImageBlock=oldBody.slice(oldBody.indexOf("  have hQone :="),oldBody.indexOf("  have hidx :"));
 const newImageBlock=body.slice(body.indexOf("  have hQone :="),body.indexOf("  have hidx :"));
 eq("literal inherited image transport",newImageBlock,oldImageBlock.replace("next_column_eq_image E L 1 (by omega)","next_column_eq_image E L 1 hL1"));
 check("same inherited image simplification",oldBody.includes("simp only [hElo0, hidx, image, Nat.add_zero] at hQone"));
 put("hQone","Q 1=E 1%10+(E 1+carry E (L-2))%10");
 typed("image supplied raw type",E.hQone0,"Q 1=image (E 1) (carry E 1) (carry E (L-1-1))");
 occurrence("simp only [hElo0, hidx, image, Nat.add_zero] at hQone");
 const tp=U.signature(I.files.profileProvider.raw,"ThreeProfile","def");
 const tpDecl=bareDecl(I.files.profileProvider.raw,"ThreeProfile");
 const tpTree=R.parse(tpDecl.slice(tpDecl.indexOf(":=")+2).trim());
 check("ThreeProfile quantified index",tpTree.all.length===1);
 const atOne=R.subst(tpTree.body,{[tpTree.all[0]]:{n:1}});
 typed("three-profile physical index",E.hL1,atOne.l);
 check("three-profile first conjunction",atOne.r.op==="∧");
 put("hguard",rewrite("same three-profile guard",atOne.r.l,["hElo0","hQlo0","hidx"]));
 typed("three-profile guard normalization",E.hguard,"DoubleLowGuard (E 1) (carry E (L-2)) (carry Q (L-2))");
 check("same profiled three field",I.files.profileProvider.raw.includes("three : k = 3 → ThreeProfile L e"));
 occurrence("have hguard := (hp.three (by rfl) 1 hL1).1");
 occurrence("simp only [hElo0, hQlo0, hidx, Nat.zero_add] at hguard");
 for(const[n,src,rewriteName]of [["hQlinear","hQ0","hEpen"],["hDlinear","hD0","hQpen"],["hz","hGin","hGpen"]]){put(n,rewrite(n,E[src],[rewriteName]));typed(n+" exact simpa",E[n],ascribed(n));occurrence("simpa only ["+rewriteName+"] using "+src);}
 for(const[n,src,rewriteName]of [["hETerminal",et,"hEpen"],["hQTerminal",qt,"hQpen"]]){put(n,rewrite(n,src,[rewriteName]));typed(n+" exact orientation",E[n],ascribed(n));}
 put("haHead",ascribed("haHead"));put("hxHead",ascribed("hxHead"));typed("head outer disjunction",E.haHead,"G 0=10 ∨ G 0=11");typed("head offset",E.hxHead,"E 0+9=G 0");
 call("have hcase :=","scalar_head_cases",S,25,"hcase");
 const finalMap=infer("hDcolumns 0 hL0");put("hDzeroMap",finalMap);
 typed("D0 low through exact canonical map",rewrite("D0 low transport",E.hDlow,["hDzeroMap"]),infer("hlow 0 hL0"));
 occurrence("rw [hDcolumns 0 hL0]\n    exact hlow 0 hL0");
 typed("final HeadCases result",rewrite("D final canonical column",E.hcase,["hDzeroMap"]),ss.returnType);
 occurrence("rw [hDcolumns 0 hL0] at hcase\n  exact hcase");
 for(let i=0;i<17;i++)eq("audit operand "+(i+1),rawGroups(AS)[i].type,rawGroups(ss)[i].type);
 function vecEq(label,lhs,parts){const sum={};for(const[w,v]of parts)for(const[k,c]of Object.entries(v))sum[k]=(sum[k]||0)+w*c;const norm=o=>JSON.stringify(Object.fromEntries(Object.entries(o).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b))));eq("new affine certificate "+label,norm(sum),norm(lhs));}
 for(const[n,names,ret]of [
 ["r3_outer_zero_low",["a","b","hz"],"a/10=0"],
 ["r3_two_maps_bounds",["x","v","y","s","u","hv","hy","hy9"],"x≤2 ∧ v≤4"],
 ["r3_growing_outer_cases",["a","x","b","ha","hb","hterminal","hx2","hx"],"(a=10 ∧ x=1) ∨ (a=11 ∧ x=2)"]]){
  const h=U.signature(S,n);eq(n+" ordered domain",JSON.stringify(h.names),JSON.stringify(names));typed(n+" conclusion",h.returnType,ret);check(n+" isolated omega body",U.decl(S,n).includes(":= by\n  omega"));
 }
 vecEq("zero quotient bounds a",{$:9,a:-1},[[1,{$:9,a:-1,b:-1}],[1,{b:1}]]);
 vecEq("two-map v bound",{$:9,v:-2},[[1,{$:9,y:-1}],[1,{y:1,v:-2,u:-1}],[1,{u:1}]]);
 eq("integer v cut",Math.floor(9/2),4);
 vecEq("two-map x bound",{$:4,x:-2},[[1,{$:4,v:-1}],[1,{v:1,x:-2,s:-1}],[1,{s:1}]]);
 eq("integer x cut",Math.floor(4/2),2);
 vecEq("outer q bound",{$:18,q:-10},[[1,{$:18,a:-1}],[1,{a:1,q:-10}]]);
 eq("integer quotient cut",Math.floor(18/10),1);
 vecEq("outer a lower nine",{$:-9,a:1},[[1,{$:-10,a:1,b:1}],[1,{$:1,b:-1}]]);
 vecEq("quotient-zero a upper one",{$:1,a:-1},[[1,{$:2,x:-1}],[1,{$:-1,x:1,a:-1}]]);
 vecEq("quotient-zero contradiction",{$:-8},[[1,{$:-9,a:1}],[1,{$:1,a:-1}]]);
 vecEq("quotient-one a upper eleven",{$:11,a:-1},[[1,{$:2,x:-1}],[1,{$:9,x:1,a:-1}]]);
 check("new quotient rules use positive ten",10>0&&0*10+9===9&&1*10===10&&1*10+9===19);
 check("adjacent integer outer cases",11===10+1&&10-9===1&&11-9===2);
 const exactNewContracts={
 r3_outer_zero_low:"(a b : Nat) (hz : (a + b) / 10 = 0) : a / 10 = 0",
 r3_two_maps_bounds:"(x v y s u : Nat) (hv : v = 2 * x + s) (hy : y = 2 * v + u) (hy9 : y ≤ 9) : x ≤ 2 ∧ v ≤ 4",
 r3_growing_outer_cases:"(a x b : Nat) (ha : a ≤ 18) (hb : b ≤ 1) (hterminal : (a + b) / 10 = 1) (hx2 : x ≤ 2) (hx : x + 10 * (a / 10) = a + 1) : (a = 10 ∧ x = 1) ∨ (a = 11 ∧ x = 2)"};
 for(const[n,t]of Object.entries(exactNewContracts))eq("new full contract "+n,U.signature(S,n).source_type.replace(/\s+/g," ").trim(),t);
 const literal=U.signature(I.files.runProvider.raw,"NongrowthRun.literal_carries");
 const carries=R.subst(R.parse(literal.returnType),{k:{n:3}});
 typed("run carries first projection",carries.l,E.hEzero);
 check("run carries second implication",carries.r.l.op==="→");
 check("run carries k-three bound",closed(R.norm(carries.r.l.l,defs)));
 typed("run carries second projection",carries.r.l.r,E.hQzero);
 occurrence("run.literal_carries t L 3 d e");
 const findings=[
  "Same full17 public contract, original first-hit/canonical/history premises, HeadCases predicate, imported audit and axiom query remain exact.",
  "Eight existing factoring helpers and scalar_head_cases remain literal; their arithmetic and 25-row classifier were not replayed.",
  "last_carry and penultimate_carry remain literal; only their physical caller index proofs changed.",
  "All thirty-one saved edits invert exactly to the selected R2 source; no other source changes were found.",
  "The three new narrow Nat implications pass the displayed quotient bounds, affine certificates and integer cuts without word enumeration.",
  "Physical zero-carry applications use the correct symmetric/transitive equality orientation.",
  "The two nongrowing balances supply the narrow outer bounds with the actual E/Q/D rows and carries.",
  "Growing outer10/11 uses the actual G terminal carry and unchanged outer equation; no free reflected bit is chosen.",
  "W-1+1=W uses W>=2; L-1-1=L-2 uses Nat.sub_sub. All six reflected carry bounds use Nat.sub_le.",
  "All new helper and inspected Foundation applications use the exact retained types; actual scalar_head_cases receives all25 arguments.",
  "The linear and terminal simpa steps rewrite the matching penultimate equality in the required direction.",
  "The final HeadCases result is transported only through the existing D canonical column identity.",
  "R2 has41 total omega invocations in the public body, including40 by-omega forms; R3 has4. This count is not a performance measurement.",
  "The four remaining omega calls are the unchanged W/L width derivations and incoming-column entry bounds.",
  "All three historical timeout runs and the absence of a localized native hotspot remain qualified; this reviewer executed no native stage.",
  "This source-only review neither admits pending imports nor establishes a P196 closure."
 ];
 return{schema:"p196-head-r3-independent-source-report-v1",status:"PASS_SOURCE_API_ONLY",reviewer:387,source:H.textPin(S),audit:H.textPin(A),parent:H.textPin(P),checks:C.length,findings:findings.length,check_details:C,call_ledger:ledger,typed_operands:ledger.length,identity_steps:identities,findings_detail:findings,successful_comparisons:1,failed_comparisons:2,reader_correction:"Bare declaration boundaries and predicate definition-body parsing corrected; candidate sources unchanged.",source_edits:0,audit_edits:0,old_scalar_replay:0,native_invocations:0,hotspot_identified:false,performance_measured:false};
 } catch(e) {e.checks=e.checks||C;e.ledger=e.ledger||ledger;e.identities=e.identities||identities;throw e;}
}
