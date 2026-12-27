function transformCopy339(before,values,H) {
 const rules=[];
 const add=(a,b,kind="literal")=>rules.push({before:a,after:b,kind});
 for(const [a,b] of [
 ["P196_Original641_52072994172.zip","P196_Original642_52079273754.zip"],
 ["ccd0e142c1763fb7d49323d316ebb8c16941b55e0896c2b92ced821086d9cedf",values.spec_sha],
 ["75ba73e9e153f2c86188a939b0164176ab3f7bf11fea79c248dacfa1e22354de",values.core_sha],
 ["abfd57b79a2ee1edeee0964c3543dd78cab4c7981e84049816ddd5ba8fd5492c",values.artifact_sha],
 ["4a652026f953799192564753fa13e9c61390c837",values.head],
 ["p196_native641_six_zero_leading_remaining","p196_native642_late_repeated_remaining"],
 ["p196_native641_original640_copy333","p196_native642_original641_copy337"],
 ["PASS_FOUR_ORIGINALS_FAILED_FIFTH_RETAINED","PASS_TWO_ORIGINALS_FAILED_THIRD_RETAINED"],
 ["ACCEPTED_EXACT_FIRST_FOUR_ORIGINAL_MODULES_ONLY","ACCEPTED_EXACT_FIRST_TWO_ORIGINAL_MODULES_ONLY"],
 ["Published Root144 authority scope","Published Root96 authority scope"],
 ["Exact four appended tuples","Exact two appended tuples"],
 ["Original26 plan scope","Original22 plan scope"],
 ["Preserved failed fifth target and21 unattempted targets","Preserved failed third target and19 unattempted targets"],
 ["Exact337 byte coverage","Exact339 byte coverage"],
 ['root_intake["failed_position"] == 5','root_intake["failed_position"] == 3'],
 ['failed["position"] == 5','failed["position"] == 3'],
 ['len(originals) == 4','len(originals) == 2'],
 ['len(root_intake["accepted"]) == 4','len(root_intake["accepted"]) == 2'],
 ['list(range(1, 5))','list(range(1, 3))'],
 ['plan["targets"][:4]','plan["targets"][:2]'],
 ['plan["targets"][4]','plan["targets"][2]'],
 ['plan["targets"][5:]','plan["targets"][3:]'],
 ['"ORIGINAL641_ACCEPTED_SUCCESS_PREFIX": 4','"ORIGINAL642_ACCEPTED_SUCCESS_PREFIX": 2'],
 ["original641","original642"],["original640","original641"],
 ["ORIGINAL641","ORIGINAL642"],["Original641","Original642"],
 ["copy641","copy642"],["selected337","selected339"],["selected333","selected337"],
 ["SELECTED337","SELECTED339"],["SELECTED333","SELECTED337"],
 ["core671","core673"],["accepted671","accepted673"],
 ["prior333","prior337"]
 ])add(a,b);
 for(const [a,b] of [[17961227578,17963728668],[1094801889,1117023216],[52072994172,52079273754],[161011863026,161031899411],[261115540,265746537],[821532118,826163115],[251339271,261115540],[671,673],[667,671],[668,672],[672,674],[337,339],[333,337],[674,678],[675,679],[26,22],[171,141],[21,19]])add(String(a),String(b),"number");
 const seen=new Set();for(const r of rules){const k=r.kind+":"+r.before;if(seen.has(k))throw Error("duplicate rule "+k);seen.add(k);}
 const escape=s=>s.replace(/[.*+?^$\{\}()|[\]\\]/g,"\\$&");
 const entries=rules.map((r,i)=>({r,i,source:r.kind==="number"?"(?<![A-Za-z0-9_])"+escape(r.before)+"(?![A-Za-z0-9_])":escape(r.before)})).sort((a,b)=>b.r.before.length-a.r.before.length);
 const re=new RegExp(entries.map(e=>"("+e.source+")").join("|"),"g"),edits=[];
 let after=before.replace(re,(...args)=>{const groups=args.slice(1,1+entries.length),j=groups.findIndex(x=>x!==undefined),e=entries[j],at=args[args.length-2];edits.push({before_offset:at,before:e.r.before,after:e.r.after,rule:e.i});return e.r.after;});
 let shift=0;for(const e of edits){e.after_offset=e.before_offset+shift;shift+=e.after.length-e.before.length;}
 let reverse=after;for(const e of [...edits].reverse()){if(reverse.slice(e.after_offset,e.after_offset+e.after.length)!==e.after)throw Error("inverse slice");reverse=reverse.slice(0,e.after_offset)+e.before+reverse.slice(e.after_offset+e.after.length);}
 if(reverse!==before)throw Error("whole inverse");
 return {source:after,delta:{schema:"p196-copy339-complete-positional-source-delta/v1",before:H.id(before),after:H.id(after),rules:rules.map((r,i)=>({...r,occurrences:edits.filter(e=>e.rule===i).length})),edits,whole_inverse_exact:true}};
}
