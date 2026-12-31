function checkNewSeventhScalar(){
 const rows=[];let visited=0;
 for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let y=0;y<=1;y++){
  visited++;const v=(x+1)%10+(17+b)%10,w=(v+1)%10+(v+y)%10;
  const applicable=b===Math.floor((x+c)/10)&&Math.floor((v+y)/10)===1;
  const conclusion=v>=9&&v<=17&&x!==0&&x!==9&&w<=16&&(w!==0||(v===9&&(x===1||x===10)&&y===1));
  rows.push({x,b,c,y,v,w,applicable,conclusion,pass:!applicable||conclusion});
 }
 if(rows.some(r=>!r.pass))throw Error("actual scalar counterconfiguration");
 return{schema:"p196-seventh-scalar-new-closed-cells-v1",visited,applicable:rows.filter(r=>r.applicable).length,rows,actual_history_claim:false,old_suites:0,native:0};
}