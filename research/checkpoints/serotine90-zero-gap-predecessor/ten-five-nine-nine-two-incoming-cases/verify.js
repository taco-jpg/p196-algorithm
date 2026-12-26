function verifyTenFiveNineNine(input, gitBlob) {
 const checks=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,value)=>{checks.push({name,passed:!!value});if(!value)throw Error(name);};
 const files=input.files, api=JSON.parse(files["API.json"]), types=JSON.parse(files["FULL_TYPES.json"]);
 check("all six complete source/API/type/audit identities",Object.entries(files).length===6&&Object.entries(files).every(([p,s])=>gitBlob(s)===input.identities[p]));
 check("full API and type endpoint records agree",same(api.endpoints,types.endpoints)&&same(api.supporting_predicate_definitions,types.supporting_predicate_definitions));
 check("full public scope is13/10/10 with33 total arguments",same(api.endpoints.map(e=>e.args.length),[13,10,10])&&api.explicit_argument_total===33);
 check("all six support definitions are nonempty named declarations",Object.entries(api.supporting_predicate_definitions).length===6&&Object.entries(api.supporting_predicate_definitions).every(([n,s])=>typeof s==="string"&&s.length>40&&s.startsWith("def "+n+" ")));
 check("support definitions occur literally in their full source",Object.entries(api.supporting_predicate_definitions).every(([n,s])=>(n==="CanonicalTwoIncoming"?files["numeric.lean"]:files["generic.lean"]).includes(s)));
 for(const e of api.endpoints){
   const source=files[e.file+".lean"], audit=files[e.file+"-audit.lean"];
   check("exact full public source boundary "+e.name,source.split(e.source_boundary).length===2);
   const example=e.header.replace("theorem "+e.name,"example")+" := by";
   check("exact unspecialized imported statement "+e.name,audit.split(example).length===2&&audit.includes("exact "+e.fully_qualified+" "+e.args.join(" ")));
 }
 check("six complete creations and inverse byte identities",input.inverse.files.length===6&&input.inverse.files.every(f=>f.before===""&&f.after===files[f.path]&&f.before_git_blob===gitBlob("")&&f.after_git_blob===gitBlob(files[f.path])));
 check("selected parent generic and numeric identities",gitBlob(input.parent_generic)==="f5f4ac6c47c91065497dd425752357314e399c41"&&gitBlob(input.parent_numeric)==="c8a134c5df7edfaabdff0fee1f19da5234481f80");
 check("four full private scalar helpers are byte-exact",input.common_helpers.startsWith("private theorem actual_column_bounds")&&input.parent_generic.includes(input.common_helpers)&&files["generic.lean"].includes(input.common_helpers)&&(input.common_helpers.match(/private theorem /g)||[]).length===4);
 check("canonical SAME-target helper is byte-exact",input.canonical_helper.startsWith("private theorem canonical_step_pair_predecessor")&&input.parent_numeric.includes(input.canonical_helper.trim())&&files["numeric.lean"].includes(input.canonical_helper));
 check("existing verified public restrictions are reused",files["generic.lean"].includes("growing_outer_ten_eight_prefix_restriction\n      q L hq hL hG h0 (Or.inl h1) (Or.inr h2) (Or.inl h3)")&&files["generic.lean"].includes("growing_five_two_impossible\n          b B hb (by omega) hbG hb0out hb1out"));
 check("generic retains two admissibilities and complete supplied join",api.endpoints[0].header.includes("(hb : Admissible B b) (ha : Admissible A a)")&&api.endpoints[0].header.includes("(hba : ∀ i, i < A → nextColumns b B i = a i)")&&api.endpoints[0].header.includes("(hW : 4 ≤ nextWidth a A)"));
 check("no caller clock or stronger width premise",!api.endpoints[0].header.includes("carry ")&&!api.endpoints[0].header.includes("4 ≤ A")&&!api.endpoints[0].header.includes("4 ≤ B"));
 check("growing source width-three boundary is retained",files["generic.lean"].includes("growing_width_three_mirror q L hL3 hG")&&files["generic.lean"].includes("(h0 : nextColumns q L 0 = 10) (h1 : nextColumns q L 1 = 5)"));
 check("both nearest clocks and third14 alternative are retained",api.supporting_predicate_definitions.TwoIncomingCases.includes("(carry a A = 1 ∧ GrowingProfile a A) ∨")&&api.supporting_predicate_definitions.NongrowingProfile.includes("(q 2 = 14 ∧ carry q 3 = 1 ∧ q 3 = 14"));
 check("last growing reflected cut is free",!api.supporting_predicate_definitions.GrowingProfile.includes("L-4"));
 check("numeric witnesses retain original target and both complete joins",api.supporting_predicate_definitions.CanonicalTwoIncoming.includes("∃ a A b B,")&&api.supporting_predicate_definitions.CanonicalTwoIncoming.includes("Canonical (orbit n 1) a A ∧ Canonical n b B")&&(api.supporting_predicate_definitions.CanonicalTwoIncoming.match(/∀ i,/g)||[]).length===2);
 check("actual age2 and SAME target d/L remain explicit",api.endpoints[2].header.includes("(hk : 2 ≤ k)")&&api.endpoints[2].header.includes("(hd : Canonical (orbit 196 k) d L)")&&files["numeric.lean"].includes("LychrelCertificates.orbit_add 196 (k-2) 2"));
 check("no admission custom axiom unsafe or native shortcut",Object.entries(files).filter(([p])=>p.endsWith(".lean")).every(([,s])=>!/(?:\bsorry\b|\badmit\b|^axiom\s|\bunsafe\b|\bnative_decide\b)/m.test(s)));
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
 const ng=cells([10,5,9,9],0),g=cells([10,5,9,9],1);
 const second=[[5,2,9,9],[5,2,9,14],[5,2,14,14]].map(t=>cells(t,0));
 const queries=[ng,g,...second];
 check("all five stored bounded relations reproduce exactly",same(queries,input.primary_queries));
 check("fixed primary calculation is1016 positions",queries.reduce((n,r)=>n+r.examined,0)===1016);
 check("nongrowing first retains exactly three coefficient alternatives",same(ng.states.map(s=>s.q),[[5,2,9,9],[5,2,9,14],[5,2,14,14]]));
 const isNG=s=>{const q=s.q,l=s.low,h=s.high;return q[0]===5&&q[1]===2&&l[1]===0&&l[2]===0&&h[1]===0&&h[2]===1&&h[3]===1&&((q[2]===9&&l[3]===0&&h[4]===1&&((q[3]===9&&l[4]===0)||(q[3]===14&&l[4]===1)))||(q[2]===14&&l[3]===1&&q[3]===14&&l[4]===1&&h[4]===0));};
 check("every nongrowing first carry profile matches",ng.states.every(isNG));
 const isG=s=>{const q=s.q,l=s.low,h=s.high;return q[0]===9&&q[1]===15&&l[1]===0&&l[2]===1&&h[1]===1&&((q[2]===3&&l[3]===0&&h[2]===0)||(q[2]===12&&l[3]===1&&h[2]===1))&&((q[3]===6&&l[4]===0&&h[3]===0)||(q[3]===15&&l[4]===1&&h[3]===1));};
 check("all eight growing first profiles match",g.states.length===8&&g.states.every(isG));
 check("both final reflected cuts survive each growing local prefix",[[9,15,3,6],[9,15,3,15],[9,15,12,6],[9,15,12,15]].every(q=>same(g.states.filter(s=>same(s.q,q)).map(s=>s.high[4]),[0,1])));
 const expected=[
 [[9,9,4,4,0,0,0,1],[9,9,9,4,1,0,0,0],[9,9,9,9,1,1,0,0]],
 [[9,14,4,7,0,0,0,0],[9,14,9,6,1,0,0,1]],
 [[14,14,6,17,0,1,1,0]]
 ];
 const actual=second.map(r=>r.states.map(s=>[r.target[2],r.target[3],s.q[2],s.q[3],s.low[3],s.low[4],s.high[3],s.high[4]]));
 check("all six correlated second tails match the SAME nearest row",same(actual,expected));
 check("second common coefficients and all shared carries match",second.flatMap(r=>r.states).every(s=>s.q[0]===2&&s.q[1]===11&&s.low[1]===0&&s.low[2]===1&&s.high[1]===1&&s.high[2]===0));
 check("primary verification is separate from preliminary deeper exploration",input.primary_queries.length===5&&input.qualifications.exploratory_queries===30&&input.qualifications.exploratory_Lean_status==="NOT_FORMALIZED_OR_ACCEPTED");
 return {schema:"p196-ten-five-nine-nine-author-verification-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",passed:checks.length,failed:0,checks,primary_queries:5,primary_positions:1016,full_argument_counts:[13,10,10],native_executions:0};
}
