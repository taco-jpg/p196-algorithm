function checkFourteenHighPorts(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")(),checks=[],projections=[],norm=s=>T.compact(T.strip(s));
 const ck=(id,b)=>{if(!b)throw Error(id);checks.push({id,status:"PASS"});};
 const s=input.source,a=input.audit,m=input.metadata,p=m.publics[0],sig=U.signature(s,p.name),body=U.decl(s,p.name);
 ck("source.pin",H.textPin(s).git_blob===m.source.git_blob);ck("audit.pin",H.textPin(a).git_blob===m.audit.git_blob);
 ck("Foundation_only",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");ck("no_holes_or_unchecked_axioms",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(clean));
 for(const n of ["back_bit","growing_balance","nongrowing_balance","column_constraints"])ck("literal_helper."+n,U.decl(s,n)===U.decl(input.helperParent,n));
 ck("public.full23",sig.names.length===23);ck("public.unique_binders",new Set(sig.names).size===23);ck("public.header",sig.header===p.header);
 ck("audit.full_literal_header",a.includes(sig.header.replace("theorem "+p.name,"example")));
 ck("audit.full_application",a.includes("exact "+m.module+"."+p.name+" "+sig.names.join(" ")));
 ck("audit.axioms",a.includes("#print axioms "+m.module+"."+p.name));
 ck("public.no_broad_omega",!body.includes("omega"));ck("public.no_false_premise",!sig.binderText.includes("False"));
 const fields=["(hi : i<N)","(hK : k i≤14)","carry k i=1 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=1","backCarry k N i=1 ∧ backCarry j N i=1 ∧ backCarry c N i=1"];
 for(const f of fields)ck("interface."+f,sig.header.includes(f));
 ck("no_palindrome_guard",!/Palindrome|Guard|residue|guard/.test(sig.header));
 for(const q of ["k","j","c","b"])ck("same_width."+q,sig.header.includes("Admissible N "+q));
 for(const [x,y,n]of[["k","j","hKJ"],["j","c","hJC"],["c","b","hCB"],["b","f","hBF"]])ck("same_map."+n,sig.header.includes("("+n+" : nextColumns "+x+" N i="+y+" i)"));
 const col=U.signature(s,"column_constraints").returnType,env={};
 for(const [v,q]of[["hKCol","k"],["hJCol","j"],["hCCol","c"],["hBCol","b"]])env[v]=col.replace(/\bq\b/g,q).replace(/\bL\b/g,"N");
 const maps={
  narrow_k_fourteen_high:{row:"kRow",args:{k:"k i",j:"j i",kn:"carry k (i+1)",kb:"backCarry k N (i+1)",jb:"backCarry j N (i+1)"}},
  narrow_j_high_nine:{row:"jRow",args:{j:"j i",c:"c i",jn:"carry j (i+1)",jb:"backCarry j N (i+1)",cb:"backCarry c N (i+1)"}},
  narrow_c_nine_zero:{row:"cRow",args:{c:"c i",b:"b i",cn:"carry c (i+1)",cb:"backCarry c N (i+1)"}},
  narrow_b_zero_output:{row:"bRow",args:{b:"b i",f:"f i",bn:"carry b (i+1)",bb:"backCarry b N i",bbn:"backCarry b N (i+1)"}},
  narrow_j_nine_kback_zero:{row:"kBackZero",args:{j:"j i",kb:"backCarry k N (i+1)"}}
 };

 ck("scalar.count5",input.linearInput.cases.length===5);
 for(const c of input.linearInput.cases){
  const z=U.signature(s,c.id),pos=z.groups.map(g=>g.slice(g.indexOf(":")+1,-1).trim()).filter(t=>t!=="Nat"),map=maps[c.id];
  ck(c.id+".premises",JSON.stringify(pos.map(norm))===JSON.stringify(c.positive.map(norm)));
  ck(c.id+".target",norm(z.returnType)===norm(c.target));
  const natCount=z.groups.filter(g=>/: Nat\)$/.test(g)).flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/)).length;
  ck(c.id+".at_most5_nats",natCount<=5);
  env[map.row]=z.returnType.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,t=>map.args[t]??t);
  ck(c.id+".single_public_application",(body.match(new RegExp("\\b"+c.id+"\\b","g"))??[]).length===1);
 }
 for(const mt of body.matchAll(/\b(h[KJCB]Col|kRow|jRow|cRow|bRow)((?:\.[12])+)\b/g)){
  const path=mt[2].slice(1).split(".").map(Number),type=T.at(env[mt[1]],path);
  ck("projection."+projections.length,typeof type==="string"&&type.length>0);projections.push({term:mt[0],type});
 }
 const final=/exact ⟨([\s\S]*?)⟩\s*$/.exec(body);ck("final.exists",!!final);
 const args=final[1].split(",").map(x=>x.trim()),targets=T.split(T.strip(sig.returnType),"∧");
 ck("final.complete13",args.length===13&&targets.length===13);
 for(let i=0;i<args.length;i++){
  const [v,...path]=args[i].split("."),type=path.length?T.at(env[v],path.map(Number)):env[v];
  ck("final.field."+i,norm(type)===norm(targets[i]));
 }
 ck("linear.PASS",input.linear.status==="PASS_EXACT_INTEGER_IMPLICATION_CHECKS_NOT_NATIVE"&&input.linear.checks===247&&input.linear.implications===5&&input.linear.clauses===240);
 return{schema:"p196-fourteen-high-ports23-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,checks,projections,public_arities:[23],source:m.source,audit:m.audit,scalar_count:5,maximum_scalar_nats:5,linear:input.linear,linear_report:input.linearReportPin,source_corrections:0,native_calls:0,global_claim:false};
}