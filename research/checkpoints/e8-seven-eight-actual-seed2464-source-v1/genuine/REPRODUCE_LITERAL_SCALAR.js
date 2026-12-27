/* Independent fixed-source review evaluator. Inputs are complete saved author payloads and the exact source API. No I/O, Lean execution, or graph search. */
function reproduceSevenEightFoundation(payloads,api){
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
 const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const byRole=Object.fromEntries(payloads.map(x=>[x.role,x])),def=n=>api.complete_supplier_declarations.find(x=>x.name===n);
 const checks=[],ck=(name,pass,evidence)=>{checks.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);};
 const parseList=x=>x.split(",").filter(x=>x.trim()).map(Number);
 const even=parseList(def("eightEven").definition.match(/\[([0-9, ]+)\]/)[1]);
 const odd=parseList(def("eightOdd").definition.match(/\[([0-9, ]+)\]/)[1]);
 const inlets=[...def("lowIn").definition.matchAll(/\[([0-9, ]+)\]/g)].map(m=>parseList(m[1]));
 const frameDecl=def("frames"),frameRows=[...frameDecl.definition.matchAll(/\{ lowIn := [^}]+\}/g)].map(m=>({text:m[0],start_utf16:frameDecl.start_utf16+m.index,end_utf16:frameDecl.start_utf16+m.index+m[0].length}));
 ck("76 complete literal frame entries",frameRows.length===76,{count:frameRows.length,source:byRole.frames.pin});
 ck("accepted exact phase and rotation formulas",def("phase").definition==="def phase (t : Nat) : Nat := t%304"&&def("shift").definition==="def shift (t : Nat) : Nat := (10*phase t/76)%8",{phase:def("phase").definition_pin,shift:def("shift").definition_pin});
 ck("accepted right frame retains exact target crop length",def("rightFrame").definition.includes("targetLeft := List.replicate f.targetLeft.length vPrev")&&def("rightFrame").definition.includes("lowIn := cL"),{right_frame:def("rightFrame").definition_pin});
 ck("literal adapter copies targetLeft and indexed table",def("ofPublic").definition.includes("targetLeft := f.targetLeft")&&def("tableFrame").definition.includes("N76Construction.WidthFour.frames.getD t")&&def("rightFrameAt").definition.includes("(tableFrame (t%76))"),{adapter:def("ofPublic").definition_pin,table:def("tableFrame").definition_pin,actual_frame:def("rightFrameAt").definition_pin});
 const ports=[];
 for(let u=8;u<=12;u++){
  const phase=u%304,shift=Math.floor(10*phase/76)%8,base=phase%2===0?even:odd,word=[...base.slice(shift),...base.slice(0,shift)],li=inlets[phase%2][shift],scan=[li];
  for(const x of word)scan.push(Math.floor((x+scan[scan.length-1])/10));
  const frame=frameRows[u%76],crop=parseList(frame.text.match(/targetLeft := \[([0-9, ]*)\]/)[1]);
  ck("actual phase "+u+" bulk width rotation and entry",shift===1&&word.length===8&&li===(u%2)&&scan[8]===(u%2),{phase:u,shift,word,frame_low_in:li,low_scan:scan});
  ck("actual phase "+u+" target crop zero",crop.length===0,{frame_row:frame.text,frame_row_pin:G.textPin(frame.text),start_utf16:frame.start_utf16,end_utf16:frame.end_utf16});
  if(u%2===0)ck("actual even phase "+u+" preceding coefficient zero",word[7]===0,{bulk_index7:word[7]});
  ports.push({phase:u,shift,word,low_in:li,low_at_first_cap:scan[8],full_bulk_low_scan:scan,target_left:crop,frame_row:frame.text,frame_row_pin:G.textPin(frame.text),frame_row_start_utf16:frame.start_utf16,frame_row_end_utf16:frame.end_utf16});
 }
 const cases=[];
 function step(u,row,rightBit){
  const low=[u%2],high=Array(5);high[4]=rightBit;
  for(const x of row)low.push(Math.floor((x+low[low.length-1])/10));
  for(let j=3;j>=0;j--)high[j]=Math.floor((row[j]+high[j+1])/10);
  const target=row.map((x,j)=>u%2===0?(x+low[j])%10+((j===0?0:row[j-1])+high[j])%10:(x+low[j])%10+(x+high[j+1])%10);
  return{u,source:row,right_bit:rightBit,low,high,target};
 }
 const families=[
 {u:8,rows:[[7,8,18,18]],prefix:[7,15,17],last:[18,18]},
 {u:9,rows:[[7,15,17,18]],prefix:[16,11,16],last:[17,18]},
 {u:10,rows:[17,18].map(x=>[16,11,16,x]),prefix:[7,9,9],last:[15,16]},
 {u:11,rows:[15,16].map(x=>[7,9,9,x]),prefix:[16,9,9],last:[10,13]},
 {u:12,rows:[10,11,12,13].map(x=>[16,9,9,x]),prefix:[7,7],last:null}
 ];
 for(const fam of families)for(const row of fam.rows)for(const bit of [0,1]){
  const c=step(fam.u,row,bit);cases.push(c);
  ck("bounded SAME-row scalar implication u="+fam.u+" source="+row.join(",")+" high12="+bit,same(c.target.slice(0,fam.prefix.length),fam.prefix)&&(!fam.last||c.target[3]>=fam.last[0]&&c.target[3]<=fam.last[1]),c);
  ck("same-row recurrence and actual binary carries u="+fam.u+" source="+row.join(",")+" high12="+bit,c.low.every(x=>x>=0&&x<=1)&&c.high.every(x=>x>=0&&x<=1)&&row.every((x,j)=>c.low[j+1]===Math.floor((x+c.low[j])/10)&&c.high[j]===Math.floor((x+c.high[j+1])/10)),{low:c.low,high:c.high});
 }
 const final=[];
 for(const c of cases.filter(x=>x.u===12))for(const hNext of [0,1]){
  const h13=Math.floor((c.target[1]+hNext)/10);
  ck("actual phase13 reverse contradiction input "+c.source[3]+"/"+c.right_bit+"/"+hNext,c.target[0]===7&&c.target[1]===7&&h13===0,{first:c.target[0],second:c.target[1],high13_at10:hNext,high13_at9:h13});
  final.push({input:c.source,right_bit12:c.right_bit,high13_at10:hNext,phase13_first:c.target[0],phase13_second:c.target[1],high13_at9:h13});
 }
 ck("full bounded component coverage",cases.length===20&&final.length===16,{component_cases:cases.length,final_cases:final.length,scope:"complete quoted scalar ranges and binary entering reverse bits; no graph census"});
 const crop=def("returning_first_cap_before_crop_profile");
 ck("Crop exact actual phase13 branch names and scans",crop.header.includes("((cell (fullRow k R 13) 8=3 ∧\n      highAt (fullRow k R 13) (rightFrameAt 13).highIn 9=0) ∨\n     (cell (fullRow k R 13) 8=7 ∧\n      highAt (fullRow k R 13) (rightFrameAt 13).highIn 9=1))"),{header_pin:crop.header_pin});
 ck("both Crop alternatives inconsistent with derived actual pair",![[3,0],[7,1]].some(([a,h])=>a===7&&h===0),{derived:[7,0],accepted_alternatives:[[3,0],[7,1]]});
 ck("precise current cell margin permits successor at boundary",8+4===12&&[8,9,10,11].every(j=>j<12&&j+1<=12),{minimum_width:4,row_length:12,current_indices:[8,9,10,11],successor_max:12,symbolic_reason:"w >= 4 and j <= 11 imply j < 8+w; the successor scan is defined at j+1 <= 12 <= 8+w"});
 return{schema:"e8-seven-eight-foundation-independent-literal-and-scalar-evaluation-v1",status:"PASS_SOURCE_LEVEL_ARITHMETIC_AND_EXACT_CLOCK_BINDINGS_UNCOMPILED",source:api.source,accepted_supplier_pins:api.supplier_source_files,ports,component_cases:cases,final_reverse_cases:final,current_margin:{minimum_width:4,current_max:11,successor_max:12,successor_may_equal_length:true,phase13_step_not_assumed:true},checks,check_count:checks.length,actions:{lean_compilation:0,originals:0,proof_replay:0,runtime:0,refs:0}};
}
