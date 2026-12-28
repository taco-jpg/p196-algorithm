function checkElevenFiveNine(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")();
 const checks=[];const ck=(id,ok,detail={})=>{if(!ok)throw Error(id+" "+JSON.stringify(detail));checks.push({id,pass:true,...detail});};
 const norm=s=>(T.strip(s).match(/[A-Za-z_][A-Za-z0-9_']*|\d+|[^\s]/g)||[]).join(" ");
 const s=input.source,a=input.audit,m=input.metadata;
 ck("source.pin",H.textPin(s).git_blob===m.source.git_blob);
 ck("audit.pin",H.textPin(a).git_blob===m.audit.git_blob);
 ck("admitted.ray.pin",H.textPin(input.ray).git_blob==="ad3d3555417ceeebee040853d685087109029643");
 ck("one.required.import",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.GrowingMatchedNineZeroRay"]));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no.unchecked.proofs",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
 for(const n of ["back_bit","growing_balance","nongrowing_balance","column_constraints"])ck("literal.helper."+n,U.decl(s,n).trim()===U.decl(input.helperParent,n).trim());
 ck("exact.public.count",(s.match(/^theorem /gm)||[]).length===2);
 const ps=m.publics.map(p=>U.signature(s,p.name));
 for(let j=0;j<ps.length;j++){const p=ps[j],meta=m.publics[j];ck(meta.name+".arity",p.names.length===[23,22][j]);ck(meta.name+".literal.header",p.header===meta.header);
 ck(meta.name+".audit.all.arguments",a.includes(p.header.replace("theorem "+meta.name,"theorem audited_"+meta.name)+" := by\n  exact "+m.namespace+"."+meta.name+" "+p.names.join(" ")));
 ck(meta.name+".axioms.printed",a.includes("#print axioms "+m.namespace+"."+meta.name));
 ck(meta.name+".no.public.omega",!/\bomega\b/.test(U.decl(s,meta.name)));
 ck(meta.name+".no.contradictory.premise",!p.binderText.includes("False"));
 ck(meta.name+".whole.SAME.ED",norm(p.binderText).includes(norm("(hED : ∀ j, j<N+3 → nextColumns e (N+2) j=d j)")));
 ck(meta.name+".no.guard.premise",!/Guard|guard/.test(p.binderText)&&!p.names.includes("s")&&!p.names.includes("q"));
 }
 ck("same.common.inputs",JSON.stringify(ps[0].groups.slice(0,-1).map(norm))===JSON.stringify(ps[1].groups.map(norm)));
 ck("core.False",ps[0].returnType==="False");
 ck("carry.one",norm(ps[1].returnType)===norm("backCarry d (N+3) i=1"));
 const scalarNames=["narrow_eleven_input_four","narrow_four_previous_five_nine","narrow_nine_previous_nine_nine","narrow_positive_bit_one"];
 for(let j=0;j<4;j++){const z=U.signature(s,scalarNames[j]),c=input.linearInput.cases[j],groups=z.groups.map(g=>({lhs:g.slice(1,g.indexOf(":")).trim(),rhs:g.slice(g.indexOf(":")+1,-1).trim()}));ck(scalarNames[j]+".Nat.count",groups.filter(g=>g.rhs==="Nat").flatMap(g=>g.lhs.split(/\s+/)).length===[5,4,2,1][j]);ck(scalarNames[j]+".premises",JSON.stringify(groups.filter(g=>g.rhs!=="Nat").map(g=>norm(g.rhs)))===JSON.stringify(c.positive.map(norm)));ck(scalarNames[j]+".conclusion",norm(z.returnType)===norm(c.target));}
 ck("four.new.integer.implications",input.linear.implications===4&&input.linear.counterexample_clauses===26&&input.linear.checks.length===30&&input.linear.native===0);
 ck("no.old.integer.replay",input.newScalarExecutions===1);
 const bodies=ps.map(p=>U.decl(s,p.header.match(/theorem (\w+)/)[1])).join("\n");
 const callRecords=[];
 for(let j=0;j<input.calls.length;j++){const c=input.calls[j],z=U.signature(c.kind==="ray"?input.ray:s,c.theorem),literal=(c.qualifier||"")+c.theorem+" "+c.args.join(" ");ck("call"+j+".arity",z.names.length===c.args.length);ck("call"+j+".literal",norm(bodies).includes(norm(literal)));callRecords.push({theorem:c.theorem,arguments:c.args,arity:z.names.length});}
 const col=U.signature(s,"column_constraints").returnType;
 const projections=[...bodies.matchAll(/\b(hFCol|hACol|hECol|hEPrevCol)((?:\.[12])+)/g)].map(x=>({base:x[1],path:x[2].split(".").slice(1).map(Number)}));
 for(let j=0;j<projections.length;j++){const p=projections[j],contract=T.at(col,p.path);ck("projection"+j+".leaf",T.split(contract,"∧").length===1);p.contract=contract;}
 ck("ray.single.application",(bodies.match(/GrowingMatchedNineZeroRay\.growing_matched_nine_zero_ray_impossible/g)||[]).length===1);
 ck("same.index.previous.successor",s.includes("Nat.sub_add_cancel (Nat.succ_le_of_lt hi0)"));
 ck("reflected.zero.from.previous.window",s.includes("Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left hEBackWindow)"));
 ck("positive.one.from.excluded.zero",s.includes("hBound (Nat.pos_of_ne_zero hNonzero)"));
 ck("construction.once",input.constructionExecutions===1);
 return{schema:"p196-eleven-five-nine-author-source-review-v1",status:"PASS_SOURCE_INTERFACES_AND_NEW_INTEGER_IMPLICATIONS_NOT_NATIVE",check_count:checks.length,checks,call_count:callRecords.length,call_arguments:callRecords.reduce((n,c)=>n+c.arity,0),calls:callRecords,projection_count:projections.length,projections,public_arities:[23,22],source:m.source,audit:m.audit,new_integer_implications:{checks:30,clauses:26,implications:4,executions:1},source_corrections:0,audit_corrections:0,native_calls:0,limitations:["This is a source-level author check, not Lean elaboration or kernel compilation.","Independent detailed proof-type review is required.","No actual196 inlet or global exclusion is established."]};
}