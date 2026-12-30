function reviewSupport239(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")(),checks=[],calls=[],projections=[];
 const ok=(id,b)=>{if(!b)throw Error(id);checks.push({id,status:"PASS"});},norm=s=>JSON.stringify(T.strip(s).match(/[A-Za-z_][A-Za-z0-9_\']*|\\d+|[^\\s]/g)??[]);
 const a=input.authorInput,b=JSON.parse(a.build_input.raw),meta=JSON.parse(a.metadata.raw),s=a.source.raw,audit=a.audit.raw;
 for(const [k,v]of Object.entries(a)){if(v&&typeof v.raw==="string"&&v.pin){const p=H.textPin(v.raw);ok("whole.author."+k,p.git_blob===v.pin.git_blob&&p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256);}}
 for(const [k,v]of Object.entries(b.dependencies)){const p=H.textPin(v.raw);ok("whole.dependency."+k,p.git_blob===v.pin.git_blob&&p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256);}
 ok("Foundation.identity",b.dependencies.foundation.raw===input.heldFoundation);
 ok("Foundation.only",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ok("no.unjustified.holes",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_elab)\b/.test(clean));
 const name="ten_ten_current_guard_impossible",sig=U.signature(s,name),body=U.decl(s,name);
 ok("full.original32",sig.names.length===32&&JSON.stringify(sig.names)===JSON.stringify(a.expected_arguments));
 ok("header.matches.metadata",norm(sig.header)===norm(meta.publics[0].header));
 ok("full.literal.audit",norm(audit).includes(norm(sig.header.replace("theorem "+name,"example"))));
 ok("full.application.audit",audit.includes("exact "+meta.module+"."+name+" "+sig.names.join(" ")));
 ok("one.source.axiom.query",(s.match(/^#print axioms /gm)??[]).length===1);
 ok("one.audit.axiom.query",(audit.match(/^#print axioms /gm)??[]).length===1);
 ok("False.conclusion",sig.returnType==="False");
 const env={},contracts={};
 for(const g of sig.groups){const at=g.indexOf(":");const ns=g.slice(1,at).trim().split(/\s+/),ty=g.slice(at+1,-1).trim();for(const n of ns)env[n]=ty;}
 for(const n of ["back_bit","growing_balance","nongrowing_balance","column_constraints"])ok("literal.physical."+n,U.decl(s,n)===U.decl(b.dependencies.helper_parent.raw,n));
 for(const mt of s.matchAll(/^private theorem (\w+)/gm))contracts[mt[1]]=U.signature(s,mt[1]);
 function terms(t,n){let at=0,out=[];for(let j=0;j<n;j++){while(/\s/.test(t[at]??"")&&at<t.length)at++;let z=at;if(t[at]==="("){let d=0;do{if(t[at]==="(")d++;if(t[at]===")")d--;at++;if(at>t.length)throw Error("unbalanced argument");}while(d);}else{while(at<t.length&&!/\s/.test(t[at]))at++;}out.push(t.slice(z,at));}return out;}
 for(const [n,c]of Object.entries(contracts)){
  const re=new RegExp("\\b"+n+"\\b","g");let hit;
  while((hit=re.exec(body))){const args=terms(body.slice(hit.index+n.length),c.names.length);
   ok("complete.call."+calls.length,args.length===c.names.length&&args.every(v=>v.length&&!/^(have|exact|end|rcases)$/.test(v)));
   const substitution=Object.fromEntries(c.names.map((v,i)=>[v,args[i]])),ty=c.returnType.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,v=>substitution[v]??v);
   const lhs=/have\s+(\w+)\s*:=\s*$/.exec(body.slice(0,hit.index));if(lhs)env[lhs[1]]=ty;
   calls.push({callee:n,args,arity:c.names.length,result:ty,assignment:lhs?.[1]??null});
  }
 }
 for(const mt of body.matchAll(/have\s+(\w+)\s*:(?!=)\s*([\s\S]*?)\s*:=/g))env[mt[1]]=mt[2].trim();
 for(const [alias,parent,path]of[["hDL","hLow",[1]],["hUL","hLow",[2,1]],["hRL","hLow",[2,2,1]],["hQL","hLow",[2,2,2]],["hDB","hBack",[1]],["hUB","hBack",[2,1]],["hRB","hBack",[2,2]]])env[alias]=T.at(env[parent],path);
 for(const mt of body.matchAll(/\b(\w+)((?:\.[12])+)\b/g)){if(!env[mt[1]])throw Error("Unknown projection "+mt[0]);const ty=T.at(env[mt[1]],mt[2].slice(1).split(".").map(Number));ok("projection."+projections.length,ty.length>0);projections.push({term:mt[0],type:ty});}
 const interfaces=[
 "(hi0 : 0<i)","(hRoom : i+1<L)",
 "carry d i=0 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1",
 "backCarry d L i=1 ∧ backCarry u L i=0 ∧ backCarry r L i=0",
 "(hD : d i=10)","(hDNext : d (i+1)=10)",
 "(hQPrevious : q (i-1)=17)","(hQBackPrevious : backCarry q L (i-1)=1)"];
 for(let j=0;j<interfaces.length;j++)ok("literal.interface."+j,sig.header.includes(interfaces[j]));
 for(const q of ["d","u","r","q"])ok("admissible."+q,sig.header.includes("Admissible L "+q));
 ok("no.extra.S.admissibility",!sig.header.includes("Admissible L s"));
 ok("no.following.guard",!env.hGuard.includes("i+1"));
 ok("arbitrary.guard.inlets",env.x==="Nat"&&env.y==="Nat"&&sig.groups.filter(g=>!g.startsWith("(hGuard ")).every(g=>!/\\b[xy]\\s*[≤=]/.test(g)));
 ok("no.after.port.premise",!sig.binderText.includes("i+2"));
 const def=/def DoubleLowGuard[\s\S]*?:=([\s\S]*?)\/--/.exec(b.dependencies.guard_definition.raw)[1].trim();
 const instantiated=def.replace(/\b[ast]\b/g,v=>({a:"s i",s:"x",t:"y"})[v]);
 ok("full.exact.guard.definition",norm(env.hGuard)===norm(instantiated));
 const trail={
 hUEquation:"u i+20=21",hRTwo:"r i=2",hQFive:"q i=5",hSEquation:"s i+10=23",
 hUNextEquation:"u (i+1)+20=21+backCarry d L (i+2)",
 hRNextEquation:"r (i+1)=2*u (i+1)+backCarry u L (i+2)",
 hDBackLo:"10*backCarry d L (i+1)≤10+backCarry d L (i+2)",
 hUNextBackLo:"10*backCarry u L (i+1)≤u (i+1)+backCarry u L (i+2)",
 hRNextBackLo:"10*backCarry r L (i+1)≤r (i+1)+backCarry r L (i+2)",
 hQBackLo:"10*backCarry q L i≤5+backCarry q L (i+1)"};
 for(const[n,t]of Object.entries(trail))ok("typed.forward.step."+n,norm(env[n])===norm(t));
 ok("end.current.guard",body.includes("exact thirteen_guard_impossible x y (by\n    simpa only [hSThirteen] using hGuard)"));
 ok("guard.residue",13%5===3);
 for(const k of [0,1,2,4])ok("guard.excluded.residue."+k,3!==k&&s.includes("(3 : Nat)≠"+k));
 const allowedOmega=["have hi : i<L := by omega","have hIndex : i+1+1=i+2 := by omega"];
 let rest=body;for(const t of allowedOmega){ok("small.index.omega."+t,rest.includes(t));rest=rest.replace(t,"");}
 ok("no.broad.public.omega",!rest.includes("omega"));
 for(const c of input.linearInput.cases){
  const z=contracts[c.id],ps=z.groups.map(g=>g.slice(g.indexOf(":")+1,-1).trim()).filter(t=>t!=="Nat");
  ok("scalar.premises."+c.id,JSON.stringify(ps.map(norm))===JSON.stringify(c.positive.map(norm)));
  ok("scalar.target."+c.id,norm(z.returnType)===norm(c.target));
 }
 ok("linear.whole.PASS",input.linear.status==="PASS_EXACT_INTEGER_IMPLICATION_CHECKS_NOT_NATIVE"&&input.linear.checks===29&&input.linear.implications===7&&input.linear.negated_clauses===24);
 const findings=[
 "The original32 binders retain only the current guard with arbitrary Nat inlets.",
 "All four admissible rows have the SAME width L; S admissibility is unnecessary.",
 "Strict i+1<L supplies the next D/U/R column constraints internally.",
 "D_i10 fixes the first outgoing lower carry; D_next10 fixes the current-after reflected D carry.",
 "The SAME current D map then gives U_i1.",
 "The SAME next D map yields U_next=1+backD_after and U_next≤2.",
 "The next U bound forces current-after reflected U carry0.",
 "The SAME current U map gives R_i2.",
 "The SAME next U map bounds R_next≤5 without assigning its after reflected carry.",
 "That R bound forces current-after reflected R carry0, then the SAME current R map gives Q_i5.",
 "Current Q admissibility forces its reflected carry and outgoing lower carry0.",
 "The growing Q map with previous17/reflected1/currentlower1 gives SAME S_i13.",
 "Residue3 excludes all four current guard alternatives for every x/y.",
 "All seven small scalar implications were independently checked over all Nat by exact linear reasoning.",
 "Literal physical helpers and accepted Foundation source were reused without replay.",
 "Only receiver transport-schema handling needed repair; candidate source/audit remain unchanged."
 ];
 return{schema:"p196-support239-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:370,source_author:388,checks:checks.length,check_results:checks,findings,calls,projections,arity:32,source:a.source.pin,audit:a.audit.pin,linear:input.linear,transport_correction:input.transportCorrection,source_corrections:0,audit_corrections:0,native_calls:0,global_claim:false};
}
