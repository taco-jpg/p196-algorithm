function closeOriginal18EvenVState(key){
 const low=key&255,high=(key>>>8)&255,prevV=(key>>>16)&31,prevA=(key>>>21)&31;
 if((low&1)!==(high&1))return null;
 let value=prevV;const values=[],highNext=[],lowNext=[];
 for(let r=0;r<8;r++){
  const l=(low>>>r)&1,h=(high>>>r)&1,nl=Math.floor((value+l)/10);
  let bit;
  if(r===0){bit=[0,1].find(b=>Math.floor((value+b)/10)===h);if(bit===undefined)return null;}
  else if(r<=4){bit=l;if(value%2!==0)return null;}
  else bit=nl;
  if(value<0||value>18||bit>1||Math.floor((value+bit)/10)!==h)return null;
  values.push(value);highNext.push(bit);lowNext.push(nl);
  value=(r===0||r===4)?((value+l)%10)+(((r===0?prevV:prevA)+h)%10):2*value+l+bit-10*(nl+h);
  if(value<0||value>18)return null;
 }
 return{values,lowNext,highNext,x13:value};
}