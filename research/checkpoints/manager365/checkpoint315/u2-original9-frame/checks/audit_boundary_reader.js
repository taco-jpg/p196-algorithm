
function maskLeanPreservingLength(s){
 const out=s.split("");let i=0,block=0,str=false;
 const blank=j=>{if(out[j]!=="\n"&&out[j]!=="\r")out[j]=" ";};
 while(i<s.length){
  if(block){
   if(s.slice(i,i+2)==="/-"){blank(i);blank(i+1);block++;i+=2;}
   else if(s.slice(i,i+2)==="-/"){blank(i);blank(i+1);block--;i+=2;}
   else {blank(i);i++;}
  }else if(str){
   if(s[i]==="\\"){blank(i);if(i+1<s.length)blank(i+1);i+=2;}
   else {if(s[i]==='"')str=false;blank(i);i++;}
  }else if(s.slice(i,i+2)==="/-"){blank(i);blank(i+1);block=1;i+=2;}
  else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){blank(i);i++;}}
  else if(s[i]==='"'){str=true;blank(i);i++;}
  else i++;
 }
 return out.join("");
}
function topBoundary(s,which){
 const t=maskLeanPreservingLength(s),stack=[];
 for(let i=0;i<t.length;i++){
  const c=t[i];
  if("([{".includes(c))stack.push(c);
  else if(")]}".includes(c))stack.pop();
  else if(!stack.length&&which==="assign"&&t.slice(i,i+2)===":=")return i;
  else if(!stack.length&&which==="colon"&&c===":"&&t[i+1]!=="=")return i;
 }
 return -1;
}
