function checkNewGrowingScalars(){
 const rows=[],failures=[];let assignments=0,antecedents=0;
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let h=0;h<=1;h++){
  assignments++;const pre=Math.floor((x+h)/10)===1&&x%10===4+9*a;
  if(pre){antecedents++;const pass=a===0&&x===14;rows.push({lemma:"growing_four_after_nine",x,a,h,pass});if(!pass)failures.push(rows[rows.length-1]);}
 }
 const first={assignments,antecedents};let a2=0,p2=0;
 for(let x=0;x<=18;x++)for(let u=0;u<=1;u++)for(let v=0;v<=1;v++)for(let c=0;c<=1;c++){
  assignments++;a2++;const pre=u===Math.floor((x+v)/10)&&(x+1)%10+(14+u)%10===5+9*c;
  if(pre){antecedents++;p2++;const pass=(c===0&&x===0&&u===0)||(c===0&&x===9&&u===1&&v===1)||(c===1&&x===18&&u===1);rows.push({lemma:"growing_five_after_fourteen",x,u,v,c,pass});if(!pass)failures.push(rows[rows.length-1]);}
 }
 return{schema:"p196-new-only-bounded-scalar-diagnostic-v1",scope:"Two newly written growing scalar implications only; no accepted scalar or old census is executed.",assignments,antecedents,failed:failures.length,per_lemma:[{name:"growing_four_after_nine",...first},{name:"growing_five_after_fourteen",assignments:a2,antecedents:p2}],antecedent_rows:rows,failures,native_acceptance:false};
}