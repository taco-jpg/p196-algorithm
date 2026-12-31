function reviewA6Short(H,P,A,F,I,M){
 const rows=[];
 const norm=s=>s.replace(/\s+/g," ").trim();
 const compact=v=>{const s=typeof v==="string"?v:JSON.stringify(v);return s&&s.length>360?{kind:typeof v==="string"?"UTF8_TEXT":"JSON",identity:H.ident(s),...(Array.isArray(v)?{items:v.length}:{})}:v;};
 const check=(name,pass,details=null)=>rows.push({name,pass:!!pass,details});
 const eq=(name,a,b)=>check(name,JSON.stringify(a)===JSON.stringify(b),{actual:compact(a),expected:compact(b)});
 const clean=s=>P.scan(s).map(d=>{const declaration=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};});
 for(const [key,pin]of Object.entries(M.inputs))eq("input identity "+key,H.ident(I[key]),pin.identity);
 const api=JSON.parse(I.API),inv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY),carrier=JSON.parse(I.COMPLETE),receipt=JSON.parse(I.RECEIPT);
 eq("author carrier member count",carrier.members.length,17);
 for(const m of carrier.members)eq("author member identity "+m.path,H.ident(m.body),m.identity);
 eq("author receipt binds complete",receipt.complete,H.ident(I.COMPLETE));
 eq("author receipt selected source",receipt.selected.source,H.ident(I.SOURCE));
 eq("author receipt member count",receipt.member_count,17);
 const ds=clean(I.SOURCE),pub=ds.filter(d=>!d.private),priv=ds.filter(d=>d.private),get=n=>ds.find(d=>d.name===n);
 const byKey={};for(const x of ["SOURCE","PARENT_SOURCE","CORE","OUTER","ENTRY","GROWING","COUPLED","UNIFORM","INCOMING","SECOND","OLDER_INCOMING"])byKey[x]=clean(I[x]);
 eq("all declarations",ds.length,24);eq("private declarations",priv.length,22);
 eq("public names",pub.map(d=>d.name),["SeventeenSixExitData","seventeen_six_short_exit"]);
 eq("public arities",pub.map(d=>d.arity),[16,17]);
 eq("source import",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenSeventeenShortExit"]);
 eq("source options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
 check("no proof placeholder or native tactic",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(P.mask(I.SOURCE)));
 check("no warning disable",!/set_option\s+(?:linter|warningAsError)/.test(P.mask(I.SOURCE)));
 check("no reserved prefix binding",!/\b(?:have|let|def|theorem)\s+prefix\b|\(prefix\s*:/.test(P.mask(I.SOURCE)));
 for(const d of ds){
   const x=[...api.public,...api.private].find(a=>a.qualified===d.qualified);
   check("API declaration present "+d.name,!!x);
   if(x)for(const k of ["kind","header","binders","args","arity","type","body","declaration"])eq("API "+d.name+" "+k,d[k],x[k]);
 }
 for(const x of api.used_public){
   const d=byKey[x.owner_key]?.find(d=>d.qualified===x.qualified);
   check("used declaration "+x.qualified,!!d);
   eq("used owner identity "+x.qualified,H.ident(I[x.owner_key]),x.source);
   if(d)for(const k of ["header","binders","args","arity","type","body","declaration"]){const expected=(k==="body"||k==="declaration")?x[k].slice(0,P.mask(x[k]).trimEnd().length).trimEnd():x[k];eq("used owner "+x.qualified+" "+k,d[k],expected);}
 }
 const parent=byKey.PARENT_SOURCE,partial=clean(I.PARTIAL);
 eq("twelve private copies",inv.private_copies.length,12);
 for(const x of inv.private_copies){
   const d=get(x.name),p=parent.find(p=>p.name===x.name);
   eq("copied private owner "+x.name,x.owner,H.ident(I.PARENT_SOURCE).git_blob);
   eq("copied private declaration "+x.name,d.declaration,p.declaration);
   eq("recorded private declaration "+x.name,x.declaration,d.declaration);
 }
 eq("partial declaration count",partial.length,20);
 for(const p of partial)eq("partial declaration retained "+p.name,get(p.name)?.declaration,p.declaration);
 eq("source creation before",inv.source_creation.before,"");
 eq("source creation full body",inv.source_creation.after,I.SOURCE);
 eq("source creation identity",inv.source_creation.after_identity,H.ident(I.SOURCE));
 const pe=inv.partial_extension;
 eq("partial extension before identity",pe.before_identity,H.ident(I.PARTIAL));
 eq("partial extension after identity",pe.after_identity,H.ident(I.SOURCE));
 eq("partial extension exact old span",I.PARTIAL.slice(pe.offset,pe.offset+pe.before.length),pe.before);
 eq("partial extension forward",I.PARTIAL.slice(0,pe.offset)+pe.after+I.PARTIAL.slice(pe.offset+pe.before.length),I.SOURCE);
 eq("partial extension exact new span",I.SOURCE.slice(pe.offset,pe.offset+pe.after.length),pe.after);
 eq("partial extension inverse",I.SOURCE.slice(0,pe.offset)+pe.before+I.SOURCE.slice(pe.offset+pe.after.length),I.PARTIAL);
 eq("public audit creation",inv.public_audit_creation.after,I.PUBLIC);
 eq("public audit creation identity",inv.public_audit_creation.after_identity,H.ident(I.PUBLIC));
 eq("full audit forward",inv.full_audit.prefix+I.PARENT_FULL+inv.full_audit.suffix,I.FULL);
 eq("full audit inverse",I.FULL.slice(inv.full_audit.prefix.length,I.FULL.length-inv.full_audit.suffix.length),I.PARENT_FULL);
 eq("full audit before identity",inv.full_audit.before_identity,H.ident(I.PARENT_FULL));
 eq("full audit after identity",inv.full_audit.after_identity,H.ident(I.FULL));
 const pa=A(I.PUBLIC,P),fa=A(I.FULL,P),oldA=A(I.PARENT_FULL,P);
 const counts=xs=>({queries:xs.length,arguments:xs.reduce((n,x)=>n+x.args.length,0),bodies:xs.filter(x=>/\brfl\b/.test(x.proof)||/^constructor\b/.test(x.proof)).length});
 eq("public complete audit counts",counts(pa),{queries:2,arguments:33,bodies:1});
 eq("full complete audit counts",counts(fa),{queries:288,arguments:2303,bodies:159});
 eq("parent audit counts",counts(oldA),{queries:286,arguments:2270,bodies:158});
 eq("full query inventory",fa.map(x=>x.query),api.full_query_inventory);
 eq("new public queries at full end",fa.slice(-2).map(x=>x.query),pub.map(d=>d.qualified));
 for(let i=0;i<oldA.length;i++)eq("inherited full assertion "+(i+1),fa[i].block,oldA[i].block);
 const auditDecl=(d,x,label)=>{
   check(label+" present",!!x);if(!x)return;
   eq(label+" arguments",x.args,d.args);
   eq(label+" binders",norm(x.binders),norm(d.binders));
   if(d.kind==="def"){
     eq(label+" full body",norm(x.type),norm(d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")"));
     eq(label+" body proof",norm(x.proof),"exact Iff.rfl");
   }else{
     eq(label+" result type",norm(x.type),norm(d.type));
     eq(label+" exact application",norm(x.proof),"exact "+d.qualified+" "+d.args.join(" "));
   }
   check(label+" own namespace before assertion",x.opens.includes(d.namespace));
 };
 for(const d of pub){auditDecl(d,pa.find(x=>x.query===d.qualified),"public "+d.name);auditDecl(d,fa.find(x=>x.query===d.qualified),"full "+d.name);}
 for(const x of api.used_public){
   const d=byKey[x.owner_key].find(d=>d.qualified===x.qualified);
   const a=fa.find(a=>a.query===x.qualified);
   check("imported audit present "+x.qualified,!!a);
   if(a){
     eq("imported audit arguments "+x.qualified,a.args,d.args);
     eq("imported audit binders "+x.qualified,norm(a.binders),norm(d.binders));
     if(d.kind==="def"){const bodyNorm=s=>norm(P.mask(s)).replace(/\s+([)\]}])/g,"$1");eq("imported audit body "+x.qualified,bodyNorm(a.type),bodyNorm(d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")"));}
     else eq("imported audit full result "+x.qualified,norm(a.type),norm(d.type));
   }
 }
 function namespaceAt(s,at){
   const st=[];
   for(const m of P.mask(s.slice(0,at)).matchAll(/^(namespace|section|end)(?:\s+([A-Za-z0-9_.]+))?\s*$/gm)){
     if(m[1]==="end")st.pop();else st.push({kind:m[1],name:m[2]||""});
   }
   return st.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");
 }
 function primitive(name,ns){
   const z=P.mask(I.FOUNDATION),re=new RegExp("^(?:def|theorem) "+name+"(?=\\s|\\()","gm");
   const m=[...z.matchAll(re)].find(m=>namespaceAt(I.FOUNDATION,m.index)===ns);
   if(!m)throw Error("missing bounded primitive "+ns+"."+name);
   const tail=z.slice(m.index+m[0].length),stop=/^(?:@\[|(?:private )?(?:def|theorem|abbrev|structure|inductive)\b|end\b)/m.exec(tail);
   const next=stop?m.index+m[0].length+stop.index:z.length;
   const raw=I.FOUNDATION.slice(m.index,next),decl=raw.slice(0,P.mask(raw).trimEnd().length).trimEnd();
   return {namespace:ns,offset:m.index,declaration:decl};
 }
 for(const x of api.primitive_requests){
   eq("primitive actual source "+x.qualified,H.ident(I.FOUNDATION),x.source);
   const ns=x.qualified.slice(0,x.qualified.lastIndexOf(".")),o=primitive(x.name,ns),a=fa.find(a=>a.query===x.qualified);
   check("primitive audit present "+x.qualified,!!a);
   if(x.name==="carry"){
     eq("original DecimalDigits carry recursion",o.declaration,"def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10");
     eq("recursive carry audit owner twice",(a.type.match(/\bDecimalDigits\.carry\b/g)||[]).length,2);
     eq("recursive carry full body",norm(a.type),"DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");
     eq("recursive carry proof",norm(a.proof),"funext n cases n <;> rfl");
   }else{
     const d=clean("namespace "+ns+"\n"+o.declaration+"\nend "+ns+"\n")[0];
     eq("primitive binder types "+x.qualified,norm(a.binders),norm(d.binders));
     eq("primitive full result or body "+x.qualified,norm(a.type),norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
   }
 }
 const data=get("SeventeenSixExitData"),main=get("six_exit_from_older"),room=get("older_six_eighth_bound"),th=get("seventeen_six_short_exit"),oldTh=parent.find(x=>x.name==="seventeen_older_short_exit");
 const sf=(x)=>F(x).map(x=>x.text);
 eq("new predicate field count",sf(data.body).length,28);
 eq("all supplied old fields",sf(byKey.OUTER.find(x=>x.name==="EightSeventeenOlderData").body),supply.complete_parent_fields.map(x=>x.text));
 eq("all supplied carry fields",sf(byKey.CORE.find(x=>x.name==="EightSeventeenCarryData").body),supply.carry_fields.map(x=>x.text));
 eq("all new supplied fields",sf(data.body),supply.new_fields.map(x=>x.text));
 eq("same original 17 binder arguments",th.args,oldTh.args);
 eq("same original 17 full binder types",norm(th.binders),norm(oldTh.binders));
 const topAnd=P.top(th.type,"∧");
 eq("whole parent result first",norm(th.type.slice(0,topAnd).trim().slice(1,-1)),norm(oldTh.type));
 eq("guarded extra result",norm(th.type.slice(topAnd+1)),norm("(q 6 = 17 → a 6 = 6 → SeventeenSixExitData L W P J a r u v q h p g b c e f)"));
 eq("single parent theorem call",(th.body.match(/\bseventeen_older_short_exit\b/g)||[]).length,1);
 eq("same witness theorem body",norm(th.body),norm("by\n  refine ⟨seventeen_older_short_exit L W P J a r u v q h p g b c e f old, ?_⟩\n  intro seventeen six\n  exact six_exit_from_older L W P J a r u v q h p g b c e f old seventeen six"));
 const allowed=new Set([...data.args,"k","n","carry","GrowingCoupledNineAt","GrowingCoupledLowExit"]);
 eq("public predicate bound identifier inventory",[...new Set(P.mask(data.body).match(/[A-Za-z_][A-Za-z_0-9']*/g)||[])].filter(x=>!allowed.has(x)),[]);
 const system=byKey.ENTRY.find(x=>x.name==="EightEntrySystem");
 eq("actual original room field",sf(system.body)[0],"8 < L");
 eq("SAME actual A admissibility field",sf(system.body)[3],"Admissible L a");
 eq("actual A4 retained field",sf(byKey.CORE.find(x=>x.name==="EightSeventeenCarryData").body)[16],"a 4 = 9");
 check("center owner and actual object",room.body.includes("have aa := system.2.2.2.1")&&room.body.includes("have center := aa.2.2.2.2 4 (by omega) (by omega)")&&room.body.includes("rw [a4] at center"));
 check("9<L before widthJ before F8",room.body.indexOf("have roomL : 9 < L")<room.body.indexOf("have roomJ : 8 < J")&&room.body.indexOf("have roomJ : 8 < J")<room.body.indexOf("have fc8 := actual_growing_cell J f 8"));
 check("F8 receives derived room",room.body.includes("actual_growing_cell J f 8 af endF (by omega) roomJ"));
 eq("older exact width relation",sf(byKey.OLDER_INCOMING.find(x=>x.name==="EightSevenOuterIncoming").body)[0],"J + 1 = L");
 eq("upper F source bound conclusion",get("two_eleven_growing_upper").type,"y ≤ 12");
 eq("lower SAME E continuation conclusion",get("continued_eighth_requires_high_e").type,"15 ≤ e");
 const requiredSpans=[
  "have roomL : 9 < L", "have roomJ : 8 < J",
  "actual_growing_cell J f 7 af endF", "actual_growing_cell J f 8 af endF",
  "GCell (f 8) (f 7) (e 8) (carry f 8) (carry f (J - 7))",
  "have lower : 4 ≤ k", "before 4 (by omega)", "before 5 (by omega)",
  "growing_nine_at W P q h p g 7 keptCtx",
  "growing_low_exit W P q h p g 7 keptCtx",
  "growing_low_exit W P q h p g 8 keptCtx"];
 for(const s of requiredSpans)check("physical source join "+s,I.SOURCE.includes(s));
 for(const q of [15,16,17,18])check("retained correlated Q7 phase "+q,data.body.includes("q 7 = "+q));
 check("universal SAME supplied exit and before",data.body.includes("∀ k, 1 ≤ k →")&&data.body.includes("GrowingCoupledLowExit W P q h p g (3 + k)")&&data.body.includes("∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)"));
 check("precise k4 pair",data.body.includes("((q 7 = 16 ∨ q 7 = 17) ∧ k = 4)"));
 check("precise k5 pair",data.body.includes("((q 7 = 15 ∨ q 7 = 18) ∧ k = 5)"));
 check("no return selection or wrapper",!/\b(?:Classical\.choose|FirstGReturn|Actual196|OriginalNine)\b/.test(P.mask(I.SOURCE)));
 check("no unconstrained new existential rows",!pub.some(d=>/∃\s+(?:a|r|u|v|q|h|p|g|b|c|e|f)\b/.test(d.type+" "+(d.kind==="def"?d.body:""))));
 const peer=JSON.parse(I.PARENT_PEER);
 eq("reuse parent peer source",peer.selected.source,H.ident(I.PARENT_SOURCE));
 eq("reuse parent peer full",peer.selected.full,H.ident(I.PARENT_FULL));
 eq("reuse parent peer source-only verdict",peer.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 const author=JSON.parse(I.AUTHOR_CHECKS);
 eq("author DATA count",author.total,639);eq("author DATA pass",author.passed,639);
 for(const [k,v]of Object.entries(api.execution))eq("author no execution "+k,v,0);
 return {schema:"p196.390.u17-a6-six-short-exit.independent-checks.v1",status:"SOURCE_DATA_ONLY_NOT_LEAN_ELABORATION",total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),checks:rows};
}
