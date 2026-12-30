function independentlyReviewSource269(input) {
 const U=(0,eval)(input.typeUtilities+"\n({parseLean,binders,makeDefinitions,expand,canonicalAst,subst})");
 const H=(0,eval)(input.hashUtilities+"\n({fingerprint})");
 const defs=U.makeDefinitions([input.admissibleDefinition,input.source242,input.source260,input.source261,input.parent,input.source]);
 const rows=[];const add=(id,pass,detail)=>rows.push({id,pass:Boolean(pass),detail});
 function lexical(ast,env=[]){
  if(ast.k==="id"){for(let i=env.length-1;i>=0;i--)if(env[i]===ast.v)return["bound",env.length-1-i];return["free",ast.v];}
  if(ast.k==="num")return["num",ast.v];
  if(ast.k==="app")return["app",lexical(ast.f,env),lexical(ast.x,env)];
  if(ast.k==="op")return["op",ast.op,lexical(ast.a,env),lexical(ast.b,env)];
  if(ast.k==="∀"||ast.k==="∃")return["quantifier",ast.k,lexical(ast.body,[...env,ast.v])];
  throw Error("Unknown lexical node "+ast.k);
 }
 const eq=(a,b)=>JSON.stringify(lexical(a))===JSON.stringify(lexical(b));
 const canonicalEq=(a,b)=>JSON.stringify(U.canonicalAst(a))===JSON.stringify(U.canonicalAst(b));
 const alphaCases=[
  ["simple","∀ a,a≤x → a≤x","∀ b,b≤x → b≤x",true],
  ["separate_scopes","(∀ a,P a) ∧ (∀ a,Q a)","(∀ b,P b) ∧ (∀ c,Q c)",true],
  ["shadowing","∀ a,∃ a,R a","∀ x,∃ y,R y",true],
  ["bound_role","∀ a,∃ b,R a","∀ x,∃ y,R y",false],
  ["free_outside","(∀ a,P a) ∧ P a","(∀ b,P b) ∧ P b",false],
  ["swapped_roles","∀ a,∃ b,R a b","∀ c,∃ d,R d c",false],
  ["nested_two","∀ a,∃ b,R a b","∀ c,∃ d,R c d",true]
 ];
 alphaCases.forEach(([id,a,b,want])=>add("lexical."+id,eq(U.parseLean(a),U.parseLean(b))===want,"Current lexical binding-role check; no global textual renaming."));
 function decl(s,name){const token="theorem "+name,start=s.indexOf(token);if(start<0||s.indexOf(token,start+token.length)>=0)throw Error("Nonunique "+name);const p=/:=\s*by\b/.exec(s.slice(start));if(!p)throw Error("Proof delimiter "+name);const chunk=s.slice(start,start+p.index);let depth=0,colon=-1;for(let i=token.length;i<chunk.length;i++){if("([{".includes(chunk[i]))depth++;if(")]}".includes(chunk[i]))depth--;if(chunk[i]===":"&&depth===0){colon=i;break;}}if(colon<0)throw Error("Result colon");return{header:chunk.slice(0,colon),result:chunk.slice(colon+1).trim(),proofStart:start+p.index+p[0].length};}
 function privateText(s,name){const token="private theorem "+name,start=s.indexOf(token);if(start<0)throw Error("Missing private "+name);const m=/\n(?:private theorem|def|theorem) /.exec(s.slice(start+1));if(!m)throw Error("Private end "+name);return s.slice(start,start+1+m.index).trimEnd();}
 const name="same_selected_base_one_six_excludes_eight_nine";
 const d=decl(input.source,name),lit=decl(input.audit,name+"_literal"),parent=decl(input.parent,"same_selected_base_one_fifteen_next_ports");
 const bs=U.binders(d.header),ls=U.binders(lit.header),ps=U.binders(parent.header),original=decl(input.originalParent,"same_selected_base_one_fifteen_next_ports"),os=U.binders(original.header);
 add("all22.arity",bs.length===22&&ls.length===22&&ps.length===22,"Current source, full literal, repaired parent.");
 bs.forEach((b,i)=>{
  add("parent.input."+i,ps[i]&&b.name===ps[i].name&&eq(b.type,ps[i].type),"Complete corresponding repaired264 input.");
  add("literal.input."+i,ls[i]&&b.name===ls[i].name&&eq(U.expand(b.type,defs),ls[i].type),"Complete literal type under lexical alpha equivalence.");
 });
 add("parent.repair.header.preserved",ps.length===os.length&&ps.every((x,i)=>x.name===os[i].name&&eq(x.type,os[i].type)),"Only current parent contract checked; prior proof suite not rerun.");
 const result=U.parseLean(d.result),literalResult=U.parseLean(lit.result),expanded=U.expand(result,defs);
 add("full.current.result",eq(expanded,literalResult),"Entire source result versus entire current full literal, preserving lexical scopes.");
 add("full.current.result.second.canonical",canonicalEq(expanded,literalResult),"Separate retained canonical AST convention agrees on the complete result.");
 add("whole.parent.source",result.k==="op"&&result.op==="∧"&&eq(result.a,U.parseLean(parent.result)),"Exact whole264 result first conjunct.");
 add("whole.parent.repair.result",eq(U.parseLean(parent.result),U.parseLean(original.result)),"Repaired264 proposition unchanged.");
 const parentLiteralNames=[...input.parentAudit.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 add("whole.parent.literal.single",parentLiteralNames.length===1,"Original full264 audit endpoint.");
 const parentLiteral=decl(input.parentAudit,parentLiteralNames[0]);
 add("whole.parent.literal",eq(U.expand(result.a,defs),U.parseLean(parentLiteral.result)),"Complete old monotonic fresh-variable literal compared lexically.");
 add("whole.parent.current.literal",literalResult.k==="op"&&literalResult.op==="∧"&&eq(literalResult.a,U.parseLean(parentLiteral.result)),"Current locally reset _lit scopes equal the complete original parent literal.");
 add("whole.parent.not.raw_rename",JSON.stringify(literalResult.a)!==JSON.stringify(U.parseLean(parentLiteral.result))&&eq(literalResult.a,U.parseLean(parentLiteral.result)),"The actual difference is binder spelling; all lexical roles match.");
 let branch=result.b,guards=0;while(branch.k==="op"&&branch.op==="→"){guards++;branch=branch.b;}
 add("guards.five",guards===5,"Original four route guards plus current U6; no Q8/9 public hypothesis.");
 const expectedTail=U.parseLean("nextColumns (nextColumns (nextColumns U L) L) L (((((finish+1)+1)+1)+1)+1)=12 ∨ nextColumns (nextColumns (nextColumns U L) L) L (((((finish+1)+1)+1)+1)+1)=13 ∨ nextColumns (nextColumns (nextColumns U L) L) L (((((finish+1)+1)+1)+1)+1)=14");
 add("guarded.same.index.survivors",eq(branch,expectedTail),"Exactly Q12/Q13/Q14 on the same finish+5 column.");
 const pp=input.source.slice(d.proofStart,input.source.indexOf("\n#check",d.proofStart));
 const args=["P","U","W","L","finish","hP","hU","hT","hR","hQ","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","hcQ","hcB","hcC","hsmall","atExit"];
 const proof=input.audit.slice(lit.proofStart,input.audit.indexOf("\n#check",lit.proofStart)).trim().split(/\s+/);
 add("literal.only.exact.application",JSON.stringify(proof)===JSON.stringify(["exact",name,...args]),"Exact theorem application with all22 arguments once in order.");
 add("parent.single.call",(pp.match(/same_selected_base_one_fifteen_next_ports/g)||[]).length===1,"One whole-parent call.");
 add("parent.complete.call",pp.includes("P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0\n    hcU hcT hcR hcQ hcB hcC hsmall atExit"),"Same original arguments and smallness assumptions.");
 const phase=decl(input.phase,"same_matched_ancestor_phase_step"),phaseBinders=U.binders(phase.header);
 add("phase.actual.arity",phaseBinders.length===11,"Exact existing phase API.");
 const map={A:U.parseLean("P"),P:U.parseLean("U"),V:U.parseLean("W"),i:U.parseLean("n"),base:U.parseLean("6")};
 const phaseBy=Object.fromEntries(phaseBinders.map(x=>[x.name,U.subst(x.type,map)]));
 const sourceBy=Object.fromEntries(bs.map(x=>[x.name,x.type]));
 add("phase.actual.hP",eq(phaseBy.hA,sourceBy.hP),"Actual P admissibility.");
 add("phase.actual.room",eq(phaseBy.hi,U.parseLean("n+1<W")),"Existing same-index kRoom, k=n+1.");
 add("phase.actual.growth",eq(phaseBy.hGrowA,sourceBy.hGrowP),"Actual P growth.");
 add("phase.actual.hPU",eq(phaseBy.hAP,sourceBy.hPU),"Complete original P-to-U relation under lexical alpha equivalence.");
 add("phase.actual.base_bound",eq(phaseBy.hBase,U.parseLean("6≤9")),"Closed numeric base bound.");
 add("phase.actual.match",eq(phaseBy.hMatch,U.parseLean("Matched P W n 6")),"Same n and actual matched6.");
 add("phase.call.once",(pp.match(/same_matched_ancestor_phase_step/g)||[]).length===1&&pp.includes("P U W n 6\n      hP kRoom hGrowP hPU (by decide) matchedSix"),"One exact phase call.");
 for(const helper of ["row_high","row_ng","inside_extended","high_zero_sum","high000_low_zero_small_u"])add("copy."+helper,privateText(input.source,helper)===privateText(input.donor268,helper),"Exact earlier helper body and header, zero new credit.");
 const needles={
  "index.n":"let n := (((((finish+1)+1)+1)+1)+1)",
  "index.next":"let k := n+1",
  "reflected.actual":"let x := carry U (L-k)\n  let y := carry T (L-k)\n  let z := carry R (L-k)",
  "future.actual":"let a := carry U (L-(k+1))\n  let b := carry T (L-(k+1))",
  "room.retained":"change k<W at kRoom",
  "match.retained":"change Matched P W n (U n) at matchedN",
  "low.actual":"change carry U k=0 at uLow",
  "explicit.q.balance":"have qEquation : Q n+40=8*U n+4*x+2*y+z := qForm",
  "six.balance":"simpa only [uSix,Nat.reduceMul] using qEquation",
  "range.same":"sixCase uSix",
  "normal.floor":"six_normal_floor (U k) base emission",
  "lower.floor":"six_lower_floor (U k) lower.2",
  "upper.floor":"six_upper_floor (U k) upper.2",
  "no.third.bit.premise":"six_low_reflected_zero (Q n) x y z balance low",
  "high.U.actual":"(row_high U L k hU kL).symm.trans xZero",
  "high.T.actual":"(row_high T L k hT kL).symm.trans yZero",
  "next.row.actual":"change T k=(U k+carry U k)%10+(U k+a)%10 at row",
  "bound.exact":"high000_low_zero_small_u (U k) (T k) a b uHigh tHigh tRow",
  "contradiction.same":"five_four_impossible (U k) lowerBound bound.1",
  "final.range":"eliminate_low_six_cases (Q n) choices notLow"
 };
 Object.entries(needles).forEach(([id,s])=>add(id,input.source.includes(s),"Exact current proof structure."));
 add("public.no.omega",!/\bomega\b/.test(pp),"No arithmetic tactic on the public existential/phase context.");
 add("no.placeholder",!/\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bby_contra\b/.test(input.source),"No new axiom or unsupported proof shortcut.");
 add("sole.parent.import",JSON.stringify(input.source.match(/^import .+$/gm))===JSON.stringify(["import OneEightLow111BaseOneFifteenNextPortsCore"]),"No donor268 import or new provider.");
 add("source.queries",(input.source.match(/^#(?:check|print axioms) /gm)||[]).length===2,"Exact source2 queries.");
 add("audit.queries",(input.audit.match(/^#(?:check|print axioms) /gm)||[]).length===2,"Exact literal2 queries.");
 const used=new Set();bs.forEach(x=>U.expand(x.type,defs,used));U.expand(result,defs,used);
 add("literal.no.project.predicates",[...used].every(n=>!new RegExp("\\b"+n+"\\b").test(lit.header+"\n"+lit.result)),"All reached project Prop predicates expanded.");
 let forward=input.prefreeze.initial_uncreated_source_text;const ops=[];
 for(const change of input.prefreeze.changes){const p=forward.indexOf(change.before);if(p<0||forward.indexOf(change.before,p+change.before.length)>=0)throw Error("Prefreeze forward uniqueness");ops.push({...change,position:p});forward=forward.slice(0,p)+change.after+forward.slice(p+change.before.length);}
 let inverse=forward;for(const op of [...ops].reverse()){if(inverse.slice(op.position,op.position+op.after.length)!==op.after)throw Error("Prefreeze inverse position");inverse=inverse.slice(0,op.position)+op.before+inverse.slice(op.position+op.after.length);}
 add("prefreeze.whole.forward",forward===input.source,"Whole private four-span transform to current source.");
 add("prefreeze.whole.inverse",inverse===input.prefreeze.initial_uncreated_source_text,"Exact original body recovered; deletion positions preserved.");
 add("prefreeze.before.pin",JSON.stringify(H.fingerprint(inverse))===JSON.stringify(input.prefreeze.before),"Whole original computed pin; no standalone old Git body claimed.");
 const beforeDecl=decl(inverse,name);
 add("prefreeze.public.type",eq(U.parseLean(beforeDecl.result),result)&&U.binders(beforeDecl.header).every((x,i)=>x.name===bs[i].name&&eq(x.type,bs[i].type)),"Public input/result unchanged.");
 add("current.parent.peer.source",input.parentPeer.source.git_blob_sha1===input.parentGit,"Actual current repair source authority bound.");
 add("current.parent.peer.audit",input.parentPeer.audit.git_blob_sha1===input.parentAuditGit,"Full parent audit unchanged.");
 add("current.parent.original.failure",input.parentPeer.actual_failure_record.git_blob_sha1===input.failureGit,"Exact original failure retained.");
 input.currentBodyJoins.forEach(x=>add("whole.current."+x.path,x.pass,"Complete carrier/index/standalone hash join."));
 return{schema:"source269-independent-current-review-comparisons-v1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,all_pass:rows.every(x=>x.pass),rows,expanded_definitions:[...used].sort(),lexical_alpha_cases:7,public_inputs:22,literal_inputs:22,source_audit_change:0,author81_replayed:false,old_suites_replayed:false,native_execution:0};
}
