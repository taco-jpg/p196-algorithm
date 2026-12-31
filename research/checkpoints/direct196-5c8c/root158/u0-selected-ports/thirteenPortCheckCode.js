"use strict";
return function checkSelectedThirteenPort() {
  const trials=[], survivors=[];
  for(let ds=0;ds<=18;ds++) for(let df6=0;df6<=1;df6++)
  for(let ef6=0;ef6<=1;ef6++) for(let ff6=0;ff6<=1;ff6++){
    const df5=Math.floor((ds+df6)/10);
    const es=(ds+1)%10+(13+df5)%10;
    const ef5=Math.floor((es+ef6)/10);
    const ff=4+(4+ef5)%10;
    const fs=es%10+(es+ef6)%10;
    const ff5=Math.floor((fs+ff6)/10);
    const selected=Math.floor((ff+ff5)/10)===1;
    const conclusion=(ds===5||ds===14)&&es===9&&ef5===1&&ef6===1&&ff===9&&fs===9&&ff5===1&&ff6===1;
    const row={ds,df6,ef6,ff6,df5,es,ef5,ff,fs,ff5,selected,conclusion};
    trials.push(row);if(selected)survivors.push(row);
  }
  return {schema:"selected-thirteen-port-scalar-check-v1",status:"EXECUTED_JS_NOT_LEAN",trials,survivors,total:trials.length,selected:survivors.length,violations:survivors.filter(x=>!x.conclusion),qualification:"New scalar boundary only. No inverse frontier, actual orbit, provider proof or Lean execution."};
};
