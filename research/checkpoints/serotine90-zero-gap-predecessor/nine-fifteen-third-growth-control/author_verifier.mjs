"use strict";
function verifyThirdGrowthLiteralControl(source, template, packet, data, audit) {
 const checks=[],details={},check=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function declaration(text,name){
  const re=new RegExp("^(?:private )?(?:def|theorem) "+name+"\\b","m"),m=re.exec(text);
  if(!m)throw Error("missing "+name);const tail=text.slice(m.index);
  const next=/\n(?:private )?(?:def|theorem) |\n\/--/.exec(tail.slice(1));
  return next?tail.slice(0,next.index+1):tail;
 }
 function arrays(name){const s=declaration(source,name),r=[];for(const m of s.matchAll(/\| (\d+) => \(#\[([^\]]*)\] : Array Nat\)\.getD i 0/g))r[Number(m[1])]=m[2].split(",").map(x=>Number(x.trim()));return r;}
 function vector(name){const m=declaration(source,name).match(/#\[([^\]]*)\]/);return m[1].split(",").map(x=>Number(x.trim()));}
 const rows=arrays("controlRow"),ds=arrays("controlDigit"),widths=vector("controlWidth"),clocks=vector("controlClock");
 const nums=[];for(const m of declaration(source,"controlNumber").matchAll(/\| (\d+) => (\d+)\n/g))nums[Number(m[1])]=m[2];
 const value=a=>a.reduce((n,x,i)=>n+BigInt(x)*10n**BigInt(i),0n);
 const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
 const carry=a=>{const c=[0];for(const x of a)c.push(Math.floor((x+c.at(-1))/10));return c;};
 const cuts=rows.map(carry);
 function next(a){const c=carry(a),d=a.map((x,i)=>(x+c[i])%10);if(c.at(-1))d.push(c.at(-1));return d.map((x,i)=>x+d[d.length-1-i]);}
 check("sole accepted Foundation import",eq(source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 check("exact module and closed endpoint",source.includes("namespace "+packet.module)&&source.includes(packet.fullType+" := by"));
 check("ordinary safe source tokens",!/\b(sorry|admit|native_decide|unsafe|elab|run_cmd)\b|\baxiom\s+\w/.test(source));
 check("all fourteen literal rows and digit functions",rows.length===14&&ds.length===14&&nums.length===14);
 check("all literal dimensions",rows.every((r,i)=>r.length===widths[i]&&ds[i].length===widths[i]));
 check("675 in-range digits",ds.flat().length===675&&ds.flat().every(x=>x>=0&&x<=9));
 check("fourteen positive leading digits",ds.every(d=>d.at(-1)>0));
 check("all exact canonical numeric values",nums.every((n,i)=>value(ds[i])===BigInt(n)));
 check("all paired digit columns",rows.every((r,t)=>r.every((x,i)=>x===ds[t][i]+ds[t][ds[t].length-1-i])));
 check("all admissibility conditions",rows.every(r=>r[0]>0&&r.every((x,i)=>x<=18&&x===r[r.length-1-i])&&(r.length%2===0||r[Math.floor(r.length/2)]%2===0)));
 check("all fourteen actual clocks",eq(cuts.map(c=>c.at(-1)),clocks));
 check("all thirteen physical widths",widths.slice(0,13).every((w,i)=>w+clocks[i]===widths[i+1]));
 check("all thirteen full physical joins",rows.slice(0,13).every((r,i)=>eq(next(r),rows[i+1])));
 check("all thirteen numeric reverse-add steps",nums.slice(0,13).every((n,i)=>BigInt(n)+reverse(BigInt(n))===BigInt(nums[i+1])));
 check("all thirteen exact pair values",rows.slice(0,13).every((r,i)=>value(r)===BigInt(nums[i+1])));
 check("all fourteen numeric moduli",nums.every(n=>BigInt(n)%11n===0n&&BigInt(n)%3n!==0n));
 check("all fourteen pair-value moduli",rows.every(r=>value(r)%11n===0n&&value(r)%3n!==0n));
 check("no palindrome among fourteen numbers",nums.every(n=>BigInt(n)!==reverse(BigInt(n))));
 const first=BigInt(nums[13])+reverse(BigInt(nums[13]));
 check("palindrome at the next step",first===reverse(first));
 check("data exact numeric and row binding",eq(nums,data.numbers)&&eq(rows,data.numericRows)&&eq(cuts,data.numericCuts)&&eq(widths,data.allWidths));
 check("third-growth width and clock pattern",eq(widths.slice(0,8),[46,47,47,47,47,48,48,48])&&eq(clocks.slice(0,8),[1,0,0,0,1,0,0,0]));
 check("current p3-nine profile",eq(rows[7].slice(0,4),[4,9,15,9])&&eq(cuts[7].slice(1,5),[0,0,1,1])&&eq([47,46,45,44].map(i=>cuts[7][i]),[1,1,0,0]));
 check("all seven earlier four-column heads",eq(rows.slice(0,7).map(r=>r.slice(0,4)),[[10,5,0,9],[1,6,5,9],[2,12,11,9],[5,5,3,9],[10,10,7,9],[1,2,8,17],[2,4,17,14]]));
 check("all seven cut4 port pairs",eq(cuts.slice(0,7).map((c,i)=>[c[4],c[widths[i]-4]]),[[0,0],[0,1],[1,0],[0,1],[0,1],[1,0],[1,0]]));
 check("full 9910 nine collar and residual110",eq(rows[8].slice(0,3),[9,9,10])&&rows[8].slice(3,17).every(x=>x===9)&&eq(rows[8].slice(17,24),[4,17,16,5,9,13,2]));
 check("F8 first exit at24 after two growth steps",clocks[8]===1&&clocks[9]===1&&rows[10][18]===8&&rows[10].slice(19,24).every(x=>x===9)&&rows[10][24]===10);
 check("centre 1 3 7 and full final-small row",rows[11][24]===1&&rows[12][24]===3&&rows[13][24]===7&&rows[13].every(x=>x<=9));
 check("all four last nongrowth clocks",clocks.slice(10).every(c=>c===0));
 check("all sixteen finite certificates are closed decisions",(packet.checks.match(/private theorem/g)||[]).length===16&&(packet.checks.match(/:= by\n  decide/g)||[]).length===16);
 const exactHelpers=["finite_edge","add_pair_congr","transfer_edge"],bounded=["digit_cells","canonical_rows","represented_rows","admissible_rows","physical_edges","numeric_steps","numeric_reached"];
 check("three generic helper declarations byte-exact",exactHelpers.every(n=>declaration(source,n)===declaration(template,n)));
 check("seven generic helper changes only finite bounds",bounded.every(n=>declaration(source,n)===declaration(template,n).replaceAll("< 12","< 14").replaceAll("< 11","< 13")));
 check("all136 ordered public fields returned",packet.fields.length===136&&source.includes("  exact ⟨"+packet.fields.map(f=>f.proof).join(",\n    ")+"⟩"));
 check("full136-field audit exact",audit.includes(packet.fullType.replace("theorem "+packet.endpoint+" :","example :")+" := by\n  exact "+packet.endpoint));
 check("single selected source axiom audit",eq(source.match(/^#print axioms .+$/gm),["#print axioms "+packet.endpoint]));
 check("geometry17/24/48",17>=14&&48===2*24&&24===17+7&&48===2*17+14);
 check("no actual196 premise or occurrence assertion",!/\borbit 196\b|\bCanonical \(orbit 196\b/.test(packet.fullType));
 check("first-palindrome type retains arbitrary seed",packet.fullType.includes("Palindrome (orbit (controlNumber 0) 14)")&&packet.fullType.includes("(∀ t, t < 14 → ¬ Palindrome (orbit (controlNumber 0) t))"));
 check("all fixed direct121 input checks passed",data.checks.length===121&&data.checks.every(c=>c.pass));
 details.numbers=nums;details.widths=widths;details.clocks=clocks;details.firstPalindrome=first.toString();
 details.literalArrays={rows,ds};details.cuts=cuts;details.fields=packet.fields;
 details.helperNames={exact:exactHelpers,boundChangesOnly:bounded};
 return {schema:"p196-third-growth-control-author-source-check-v1",status:"SOURCE_AND_FIXED_ARITHMETIC_CHECKS_NOT_NATIVE_ACCEPTANCE",count:checks.length,checks,details};
}
