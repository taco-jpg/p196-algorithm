function checkNewScalarData(){
 const records=[];
 for(let u=0;u<=18;u++)for(let e=0;e<=1;e++)for(let f=0;f<=1;f++){
  const t=(u+1)%10+(u+e)%10;
  if(Math.floor((u+e)/10)===1&&Math.floor((t+f)/10)===1)records.push({kind:"two_high_lower",u,t,e,f,pass:u>=14});
 }
 for(let p=0;p<=10;p++)for(let k=0;k<=1;k++){
  const u=p%10+(4+k)%10;if(u>=14)records.push({kind:"growing_P_output",p,k,u,pass:u===14&&p===9&&k===1});
 }
 for(let e=0;e<=1;e++)for(let f=0;f<=1;f++)for(let g=0;g<=1;g++){
  const t=15%10+(14+e)%10,r=t%10+(t+f)%10,q=r%10+(r+g)%10;
  if(Math.floor((t+f)/10)===1&&Math.floor((r+g)/10)===1)records.push({kind:"fourteen_profile",t,r,q,e,f,g,pass:t===9&&r===9&&q===9&&e===0&&f===1&&g===1});
 }
 return {schema:1,status:records.every(x=>x.pass)?"PASS_NEW_BOUNDED_SCALAR_DATA_NOT_LEAN_VERIFICATION":"FAIL_NEW_SCALAR_DATA",records,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,old_suites_rerun:false,native_calls:0};
}
return {checkNewScalarData};