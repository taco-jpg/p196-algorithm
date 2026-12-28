function checkNewLowerFourteenScalars(){
 const records=[];
 for(let p=9;p<=18;p++)for(let k=0;k<=1;k++){
  const u=p%10+(4+k)%10,antecedent=u>=14;
  records.push({lemma:"lower_four_output_fourteen",p,k,u,antecedent,pass:!antecedent||(u===14&&p===9&&k===1)});
 }
 for(let e=0;e<=1;e++)for(let f=0;f<=1;f++)for(let g=0;g<=1;g++){
  const t=(9+1)%10+(9+e)%10,r=t%10+(t+f)%10,q=r%10+(r+g)%10;
  const antecedent=Math.floor((9+e)/10)===0&&Math.floor((t+f)/10)===1&&Math.floor((r+g)/10)===1;
  records.push({lemma:"nine_one_low_profile",e,f,g,t,r,q,antecedent,pass:!antecedent||(t===9&&r===9&&q===9&&e===0&&f===1&&g===1)});
 }
 return {schema:1,status:records.every(x=>x.pass)?"PASS_NEW_SCALAR_DATA":"FAIL",checks:records.length,failed:records.filter(x=>!x.pass).length,records,only_new_scalar_joins:true,old_scalar_suites_rerun:0,native_calls:0,lean_proof_claim:false};
}
return {checkNewLowerFourteenScalars};
