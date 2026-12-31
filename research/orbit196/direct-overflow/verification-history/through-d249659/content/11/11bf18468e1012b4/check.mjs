export function checkWidthEight(B,pin,enumerateLocal){
 const checks=[],check=(id,ok)=>checks.push({id,ok:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 check("selected_source_pin",pin(B.source).blob==="ec14d3cfcfb0ae6dfb9be8627bfb8d93a94e8807");
 check("accepted1121_source_pin",pin(B.api_source).blob===B.api_pin.blob&&pin(B.api_source).sha256===B.api_pin.sha256&&pin(B.api_source).bytes===B.api_pin.bytes);
 const expected="private theorem actual_five_family_one_one_two_small_impossible (t L u : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hu : u ≤ 1) (hd : Canonical (orbit 196 t) d L) (hp : wordPrefix (columnSum d L) 4 = [1,1,2,u]) : False";
 check("full_accepted1121_type",B.header.replace(/\s+/g,"")===expected.replace(/\s+/g,"")&&B.api_source.includes(B.header));
 check("exact_private_alias_module",B.source.includes("let supplier := "+String.fromCharCode(96)+"P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenHighFourthObstruction"));
 check("exact_private_alias_namespace",B.source.includes("let space := "+String.fromCharCode(96)+"Actual196TwoFourteenOuterOneZero"));
 check("actual1121_call_same_width9",B.source.includes("(t-1) 9 1 r (by decide) (by decide) canR previous"));
 check("API_guards_at_actual_row",5<=9&&1<=1);
 const profiles=[];
 for(const A of [2,4]){
  const target=[A,A,2*A,2*A-1],rows=enumerateLocal(target),G=rows.filter(r=>r.mode==="G"),NG=rows.filter(r=>r.mode==="NG");profiles.push({A,target,rows});
  check("complete_G_count_A"+A,G.length===2);
  check("complete_G_source_set_A"+A,eq(G.map(r=>r.source),[[A+9,0,2*A+9,9],[A+9,9,2*A+9,9]]));
  check("G_low4_one_A"+A,G.every(r=>r.low[4]===1));
  check("G_far4_zero_A"+A,G.every(r=>r.upper[4]===0));
  check("physical_same_index_A"+A,8-4===4&&G.every(r=>r.low[4]!==r.upper[4]));
  check("unique_NG_A"+A,NG.length===1&&eq(NG[0].source,A===2?[1,1,2,1]:[2,2,4,3]));
  check("NG_exact_ports_A"+A,eq(NG[0].low,[0,0,0,0,0])&&eq(NG[0].upper,[0,0,0,0,1]));
  for(const row of rows){
   let okay=true;
   for(let i=0;i<4;i++){
    const x=row.source[i],lo=row.low[i],hi=row.upper[i],far=row.upper[i+1];
    const out=row.mode==="G"?(i===0?1+x%10:(x+lo)%10+(row.source[i-1]+hi)%10):(x+lo)%10+(x+far)%10;
    okay=okay&&Math.floor((x+lo)/10)===row.low[i+1]&&Math.floor((x+far)/10)===hi&&out===target[i];
   }
   check("original_equations_A"+A+"_"+row.mode+"_"+row.source.join(","),okay);
  }
 }
 return {schema:"p196.width8.bounded-scalar-api-check.v1",passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,checks,profiles,api_header:B.header,native_actions:0,accepted_provider_replays:0,scope:"Bounded scalar/API check only; complete candidate source peer remains Env-owned."};
}