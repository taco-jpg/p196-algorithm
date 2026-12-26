function verifyTenFourteenNineNine(input, gitBlob) {
 const checks=[], queries=[];
 function check(name,ok){checks.push({name,passed:!!ok});if(!ok)throw Error(name);}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const cells=(function predecessorCells(target, clock) {
  let states = [{q:[], low:[0], high:[clock]}], examined=0;
  for(let i=0;i<target.length;i++){
    const next=[];
    for(const state of states)for(let q=(i===0?1:0);q<=18;q++)for(let high=0;high<=1;high++){
      examined++;
      const low=state.low[i], highPrevious=state.high[i];
      if(Math.floor((q+high)/10)!==highPrevious)continue;
      const emission=clock===0?((q+low)%10+(q+high)%10):(i===0?q%10+1:(q+low)%10+(state.q[i-1]+highPrevious)%10);
      if(emission!==target[i])continue;
      next.push({q:state.q.concat(q),low:state.low.concat(Math.floor((q+low)/10)),high:state.high.concat(high)});
    }
    states=next;
  }
  return {target,clock,examined,states};
});
 const query=(p,c)=>{const r=cells(p,c);queries.push(r);return r;};
 const first=query([10,14,9,9],0);
 check("first exact two NG prefixes",same(first.states.map(x=>x.q),[[5,7,4,9],[5,7,4,14]]));
 check("first all low and reflected carries",first.states.every(x=>same(x.low.slice(0,4),[0,0,0,0])&&same(x.high,[0,0,0,1,1])&&x.low[4]===(x.q[3]===14?1:0)));
 check("first growth excluded",query([10,14,9,9],1).states.length===0);
 const a=query([5,7,4,9],0),b=query([5,7,4,9],1),c=query([5,7,4,14],0),d=query([5,7,4,14],1);
 check("second NG9",same(a.states.map(x=>x.q),[[2,13,11,14]]));
 check("second NG14",same(c.states.map(x=>x.q),[[2,13,11,16]]));
 check("second G14 impossible",d.states.length===0);
 check("second G9 scalar count",b.states.length===16);
 check("second G9 all exact correlations",b.states.every(x=>x.q[0]===14&&x.low[1]===1&&[2,11].includes(x.q[1])&&[2,11].includes(x.q[2])&&[7,16].includes(x.q[3])&&x.low[2]===(x.q[1]===11?1:0)&&x.high[1]===x.low[2]&&x.low[3]===(x.q[2]===11?1:0)&&x.high[2]===x.low[3]&&x.low[4]===(x.q[3]===16?1:0)&&x.high[3]===x.low[4]));
 for(const [p,out]of[[[2,13,11,14],[1,6,15,16]],[[2,13,11,16],[1,6,15,17]]]){
  check("third NG "+p.join("/"),same(query(p,0).states.map(x=>x.q),[out]));
  check("third G "+p.join("/"),query(p,1).states.length===0);
 }
 for(const p of[[1,6,15,16],[1,6,15,17]])for(const c of[0,1])check("fourth impossible "+p.join("/")+" clock"+c,query(p,c).states.length===0);
 check("incorrect three-column shortcut rejected",same(query([1,6,15],1).states,[{q:[10,5,9],low:[0,1,0,0],high:[1,0,1,1]}]));
 check("exact15 fixed queries3124 positions",queries.length===15&&queries.reduce((n,x)=>n+x.examined,0)===3124);
 const api=JSON.parse(input.api), types=JSON.parse(input.types), inverse=JSON.parse(input.inverse);
 for(const[k,p]of Object.entries(input.pins))check("exact content "+k,gitBlob(input[k])===p);
 check("full3 endpoint43 argument scope",same(api.explicit_argument_counts,[23,10,10])&&api.explicit_argument_total===43&&api.endpoints.length===3);
 check("literal types and definitions agree",same(api.endpoints,types.endpoints)&&same(api.supporting_predicate_definitions,types.supporting_predicate_definitions));
 const binders=h=>{let s=h.slice(h.indexOf("\n"),h.lastIndexOf(" :\n")),depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if(s[i]==="("){if(!depth)start=i+1;depth++;}if(s[i]===")"){depth--;if(!depth)out.push(...s.slice(start,i).split(":")[0].trim().split(/\s+/));}}if(depth)throw Error("binder imbalance");return out;};
 for(const e of api.endpoints){
  check("whole source header "+e.name,input[e.file].includes(e.source_boundary));
  check("every explicit binder "+e.name,same(binders(e.header),e.args)&&e.args.length===e.explicit_arguments);
  check("full imported invocation "+e.name,input[e.file+"Audit"].includes(e.header.replace("theorem "+e.name,"example")+" := by")&&input[e.file+"Audit"].includes("exact "+e.fully_qualified+" "+e.args.join(" ")));
 }
 check("no proof escape",!/\b(sorry|admit|native_decide|axiom)\b/.test(input.generic+"\n"+input.numeric));
 check("generic only old verified import",same([...input.generic.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes"]));
 check("numeric only new generic import",same([...input.numeric.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[api.modules.generic.module]));
 check("actual age and SAME target explicit",api.endpoints[2].header.includes("(hk : 4 ≤ k)")&&api.endpoints[2].header.includes("Canonical (orbit 196 k) d L"));
 check("exact actual age transport",input.numeric.includes("(LychrelCertificates.orbit_add 196 (k-4) 4).symm"));
 const decl=(s,n)=>{const i=s.indexOf("private theorem "+n+"\n");if(i<0)throw Error(n);const j=s.slice(i+1).search(/\n(?:private theorem|\/--|theorem|#print)/);return s.slice(i,i+1+j).trimEnd();};
 for(const n of["actual_column_bounds","actual_nongrowing_cell","growing_successor_emission","growing_width_three_mirror","growing_two_thirteen_impossible"])check("exact reused scalar helper "+n,decl(input.generic,n)===decl(input.priorGeneric,n));
 check("exact reused canonical helper",decl(input.numeric,"canonical_step_pair_predecessor")===decl(input.priorNumeric,"canonical_step_pair_predecessor"));
 check("fourth port not discarded",input.generic.includes("(h3 : 16 ≤ nextColumns q L 3)")&&input.generic.includes("have hh3eq : carry q (L-3) = 1 := by omega"));
 check("three real width3 checks",(input.generic.match(/growing_width_three_mirror (?:q L hL3 hG|b B hB3 hbG)/g)||[]).length===3);
 check("full six-file creation inverse",inverse.files.length===6&&inverse.files.every(r=>r.before===null&&gitBlob(r.after_text)===r.after_git_blob));
 check("all six selected files bound",Object.values(input.pins).every(p=>inverse.files.some(r=>r.after_git_blob===p)));
 check("earlier source variant retained",gitBlob(inverse.earlier_source_variant.text)===inverse.earlier_source_variant.git_blob);
 return {schema:"p196-ten-fourteen-nine-nine-author-verification-v1",status:"SOURCE_AND_FIXED_SCALAR_PASS_NATIVE_PENDING",checks,passed:checks.length,failed:0,queries,fixed_queries:15,positions:3124,max_columns:4,scalar_relation_is_overapproximation:true,no_realization_asserted:true,native_executed:false};
}
