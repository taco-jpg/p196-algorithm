function verifyNg367() {
  const checks=[];
  function check(name,condition,details){if(!condition)throw new Error(name);checks.push({name,pass:true,details});}
  function ngStep(front,y){
    const out=[];
    for(const s of front)for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){
      const u=Math.floor((x+s.low)/10);
      if(s.high!==Math.floor((x+z)/10))continue;
      if(y!==(x+s.low)%10+(x+z)%10)continue;
      out.push({coeff:[...s.coeff,x],cuts:[...s.cuts,u],reflected:[...s.reflected,z],low:u,high:z});
    }
    return out;
  }
  function gOuter(y){
    const out=[];
    for(let x=1;x<=18;x++)for(let z=0;z<=1;z++){
      const u=Math.floor(x/10);
      if(Math.floor((x+z)/10)!==1||y!==x%10+1)continue;
      out.push({coeff:[x],cuts:[0,u],reflected:[1,z],prev:x,low:u,high:z});
    }
    return out;
  }
  function gStep(front,wanted){
    const out=[];
    for(const s of front)for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){
      const u=Math.floor((x+s.low)/10);
      if(s.high!==Math.floor((x+z)/10))continue;
      const y=(x+s.low)%10+(s.prev+s.high)%10;
      if(wanted!==null&&wanted!==y)continue;
      out.push({coeff:[...s.coeff,x],cuts:[...s.cuts,u],reflected:[...s.reflected,z],prev:x,low:u,high:z,emitted:y});
    }
    return out;
  }
  let ng=[{coeff:[],cuts:[0],reflected:[0],low:0,high:0}];
  const ngLevels=[];
  for(const y of [6,12,14]){ng=ngStep(ng,y);ngLevels.push(ng);}
  check("NG 6/12/14 unique head",ng.length===1&&ng[0].coeff.join(",")==="3,6,7");
  check("NG three low cuts zero",ng[0].cuts.every(x=>x===0));
  check("NG three reflected cuts zero",ng[0].reflected.every(x=>x===0));
  const ngFourth={};
  for(const [y,x,z]of [[6,3,0],[4,2,0],[9,4,1]]){
    const out=ngStep(ng,y);ngFourth[y]=out;
    check("NG fourth "+y,out.length===1&&out[0].coeff[3]===x&&out[0].low===0&&out[0].high===z);
  }
  const lowStart=[{coeff:[],cuts:[0],reflected:[0],low:0,high:0}];
  const hHead1=ngStep(lowStart,3),hHead2=ngStep(hHead1,6);
  check("NG output3/6 forces1/13",hHead2.length===1&&hHead2[0].coeff.join(",")==="1,13");
  check("NG output3/6 exact cuts",hHead2[0].cuts.join(",")==="0,0,1"&&hHead2[0].reflected.join(",")==="0,1,0");
  const ngOne=ngStep(lowStart,1).filter(s=>s.coeff[0]>0);
  check("positive NG outer cannot output1",ngOne.length===0);
  const gOne=gOuter(1),gOne13=gStep(gOne,13);
  check("G outer1 forces source10",gOne.length===2&&gOne.every(s=>s.coeff[0]===10&&s.cuts[1]===1));
  check("G output1/13 impossible",gOne13.length===0);
  const g3=gOuter(3),g36=gStep(g3,6),g367=gStep(g36,7);
  check("G outer3 forces source12",g3.length===2&&g3.every(s=>s.coeff[0]===12&&s.cuts[1]===1));
  check("G second6 exact alternatives",g36.length===4&&g36.every(s=>
    (s.coeff[1]===3&&s.cuts[2]===0&&s.reflected[1]===0)||
    (s.coeff[1]===12&&s.cuts[2]===1&&s.reflected[1]===1)));
  check("G third7 exact alternatives",g367.length===8&&g367.every(s=>
    (s.coeff[2]===4&&s.cuts[3]===0&&s.reflected[2]===0)||
    (s.coeff[2]===13&&s.cuts[3]===1&&s.reflected[2]===1)));
  const gAllFourth=gStep(g367,null),gFourth2=gStep(g367,2),gFourth3=gStep(g367,3),gFourth4=gStep(g367,4);
  check("G fourth lower bound3",gAllFourth.length>0&&gAllFourth.every(s=>s.emitted>=3));
  check("G fourth2 impossible",gFourth2.length===0);
  check("G fourth3 exact source/cuts",gFourth3.length===2&&gFourth3.every(s=>
    s.coeff[2]===13&&s.coeff[3]===9&&s.cuts[3]===1&&s.cuts[4]===1&&s.reflected[3]===0&&s.reflected[4]===0));
  check("G fourth4 locally survives",gFourth4.length===10);
  check("G outer12 impossible",gOuter(12).length===0);
  const trap=[];
  for(let x=0;x<=18;x++)for(let z=0;z<=1;z++)for(let t=0;t<=1;t++){
    if(Math.floor((x+z)/10)!==0)continue;
    const y=(x+1)%10+9;
    if(Math.floor((y+t)/10)!==0)continue;
    trap.push({x,nextHigh:z,nextQHigh:t,emitted:y,nextLow:Math.floor((x+1)/10)});
  }
  check("nine trap unique continuation",trap.length===1&&JSON.stringify(trap[0])===JSON.stringify({x:9,nextHigh:0,nextQHigh:0,emitted:9,nextLow:1}));
  function step(row){
    const carries=[0],digits=[];
    for(const x of row){const n=x+carries[carries.length-1];digits.push(n%10);carries.push(Math.floor(n/10));}
    if(carries[row.length])digits.push(carries[row.length]);
    return {input:row,carries,digits,width:digits.length,columns:digits.map((x,i)=>x+digits[digits.length-1-i])};
  }
  const rows=[step([1,13,3,1,13,13,1,3,13,1])];
  for(let i=0;i<2;i++)rows.push(step(rows[rows.length-1].columns));
  check("control three width10 rows",rows.length===3&&rows.every(s=>s.input.length===10&&s.width===10));
  check("control all coefficients admissible",rows.every(s=>s.input[0]>0&&s.input.every(x=>Number.isInteger(x)&&x>=0&&x<=18)));
  check("control all rows symmetric",rows.every(s=>s.input.every((x,i)=>x===s.input[9-i])));
  check("control all three NG clocks",rows.every(s=>s.carries[10]===0));
  check("control both complete joins",JSON.stringify(rows[0].columns)===JSON.stringify(rows[1].input)&&JSON.stringify(rows[1].columns)===JSON.stringify(rows[2].input));
  check("control q full row",rows[1].input.join(",")==="3,6,7,3,7,7,3,7,6,3");
  check("control a full row",rows[2].input.join(",")==="6,12,14,6,14,14,6,14,12,6");
  check("control accepted entry head",rows[2].columns.slice(0,4).join(",")==="13,5,9,14");
  check("control q four low/reflected cuts",rows[1].carries.slice(1,5).every(x=>x===0)&&[9,8,7,6].every(i=>rows[1].carries[i]===0));
  check("control a entry cuts",rows[2].carries.slice(1,5).join(",")==="0,1,1,0"&&[9,8,7,6].map(i=>rows[2].carries[i]).join(",")==="1,1,0,1");
  check("control missing extra-edge head",rows[0].input[0]===1&&rows[0].input[1]===13);
  return {schema:"p196-ng367-author-fixed-scalar-v1",status:"ARITHMETIC_ONLY_NATIVE_PENDING",checks,check_count:checks.length,
    ngLevels,ngFourth,ngOne,hHead1,hHead2,gOne,gOne13,g3,g36,g367,gFourth2,gFourth3,gFourth4,
    all_fourth_count:gAllFourth.length,all_fourth_minimum:Math.min(...gAllFourth.map(s=>s.emitted)),
    trap_candidates:76,trap,control:rows,original196_membership_asserted:false,
    proof_execution_count:0,controller_ref_payload_actions:0};
}
