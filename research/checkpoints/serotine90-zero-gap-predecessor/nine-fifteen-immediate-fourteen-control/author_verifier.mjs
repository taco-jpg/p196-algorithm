function verifyImmediateFourteenSource(source,expected){
 const fail=m=>{throw Error(m);}, out=[];
 const check=(name,ok,details)=>{if(!ok)fail(name);out.push({name,status:"PASS",details});};
 const between=(a,b)=>source.slice(source.indexOf(a),source.indexOf(b));
 const parseArrays=s=>[...s.matchAll(/\| (\d+) => \(#\[([^\]]*)\] : Array Nat\)\.getD i 0/g)].map(m=>({t:Number(m[1]),xs:m[2].split(",").map(x=>Number(x.trim()))}));
 const rows=parseArrays(between("def controlRow","def controlDigit"));
 const digits=parseArrays(between("def controlDigit","def controlNumber"));
 const nums=[...between("def controlNumber","def controlWidth").matchAll(/\| (\d+) => (\d+)/g)].map(m=>({t:Number(m[1]),n:BigInt(m[2])}));
 check("literal-row-digit-number-counts",rows.length===12&&digits.length===12&&nums.length===12);
 const ds=n=>[...n.toString()].reverse().map(Number);
 const rev=n=>BigInt([...n.toString()].reverse().join(""));
 const val=xs=>xs.reduce((a,x,i)=>a+BigInt(x)*10n**BigInt(i),0n);
 const pair=xs=>xs.map((x,i)=>x+xs[xs.length-1-i]);
 const equal=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const carry=[];
 for(let t=0;t<12;t++){
  const r=rows[t].xs,d=digits[t].xs,n=nums[t].n,L=expected.widths[t];
  check("canonical-row-"+t,rows[t].t===t&&digits[t].t===t&&nums[t].t===t&&d.length===L&&r.length===L&&d[L-1]>0&&d.every(x=>x>=0&&x<=9)&&val(d)===n&&equal(ds(n),d)&&equal(pair(d),r),{width:L,number:String(n)});
  check("admissibility-"+t,r[0]>0&&r.every((x,i)=>x<=18&&x===r[L-1-i]&&(i!==L-1-i||x%2===0)));
  check("moduli-and-asymmetry-"+t,n%11n===0n&&n%3n!==0n&&rev(n)!==n,{mod11:Number(n%11n),mod3:Number(n%3n)});
  check("saved-data-identities-"+t,equal(r,expected.rows[t])&&equal(d,expected.digits[t])&&String(n)===expected.values[t]);
  if(t<11){
   const c=[0],o=[];
   for(let i=0;i<L;i++){const z=r[i]+c[i];o.push(z%10);c.push(Math.floor(z/10));}
   if(c[L]!==0)o.push(c[L]);
   carry.push(c);
   check("complete-physical-numeric-edge-"+t,c[L]===expected.clocks[t]&&o.length===expected.widths[t+1]&&equal(o,digits[t+1].xs)&&equal(pair(o),rows[t+1].xs)&&n+rev(n)===nums[t+1].n&&val(r)===nums[t+1].n,{clock:c[L],targetWidth:o.length});
  }
 }
 const prefix=between("private theorem checked_prefix_scalars","private theorem checked_target_scalars");
 const scalarChecks=[];
 for(const m of prefix.matchAll(/controlRow (\d+) (\d+) = (\d+)/g))scalarChecks.push(rows[+m[1]].xs[+m[2]]===+m[3]);
 for(const m of prefix.matchAll(/carry \(controlRow (\d+)\) (\d+) = (\d+)/g))scalarChecks.push(carry[+m[1]][+m[2]]===+m[3]);
 check("all40-exact-prefix-and-carry-scalars",scalarChecks.length===40&&scalarChecks.every(Boolean));
 const targets=between("private theorem checked_target_scalars","private theorem add_pair_congr");
 const targetChecks=[...targets.matchAll(/controlRow (\d+) (\d+) = (\d+)/g)].map(m=>rows[+m[1]].xs[+m[2]]===+m[3]);
 check("all16-exact-target-scalars",targetChecks.length===16&&targetChecks.every(Boolean));
 check("complete-residual-tail-and-nine-collar",equal(rows[6].xs.slice(0,3),[9,9,10])&&rows[6].xs.slice(3,17).every(x=>x===9)&&equal(rows[6].xs.slice(17,24),[4,17,16,5,9,13,2]));
 const e=rows[8].xs,h=rows[9].xs,k=rows[10].xs,m=rows[11].xs;
 check("full-F8-continuation",e[18]===8&&e[19]===9&&e.slice(19,24).every(x=>x===9)&&e[24]===10&&h[24]===1&&k[24]===3&&m[24]===7&&m.every(x=>x<=9)&&expected.clocks.slice(8,11).every(x=>x===0));
 const asym=source.match(/private def asymmetryIndex[\s\S]*?#\[([^\]]+)\]/)[1].split(",").map(Number);
 check("twelve-explicit-nonpalindrome-witnesses",asym.length===12&&asym.every((i,t)=>i<digits[t].xs.length&&digits[t].xs[i]!==digits[t].xs[digits[t].xs.length-1-i]));
 check("sole-Foundation-import",equal([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 check("no-native-or-placeholder-proof",!/(^|\s)(sorry|admit|native_decide|axiom|elab|by_contra|congrArg2)(\s|$)/m.test(source));
 check("zero-argument-public-header",source.includes("theorem nongrowing_b_immediate_fourteen_residual_control :\n"));
 const head=source.slice(source.indexOf("theorem nongrowing_b_immediate_fourteen_residual_control :"),source.indexOf(" := by",source.indexOf("theorem nongrowing_b_immediate_fourteen_residual_control :")));
 let dep=0,ands=0;
 for(const ch of head){if(ch==="(")dep++;else if(ch===")")dep--;else if(ch==="∧"&&dep===0)ands++;}
 check("full96-field-top-level-type",ands+1===96,{fields:ands+1});
 check("actual196-membership-not-asserted",head.includes("controlNumber 0 ≠ 196")&&!/orbit\s+196|orbit196/.test(head));
 check("full-universal-join-and-orbit-fields",head.includes("t < 11 →")&&head.includes("nextColumns (controlRow t) (controlWidth t) i = controlRow (t+1) i")&&head.includes("orbit (controlNumber 0) t = controlNumber t"));
 return {schema:"p196-immediate-fourteen-source-author-verification-v1",status:"COMPUTATIONAL_AND_SOURCE_CHECKS_PASS_NOT_LEAN_ACCEPTANCE",checks:out,count:out.length,widths:expected.widths,clocks:expected.clocks,values:nums.map(x=>String(x.n))};
}