function maskPythonSource(s){
 let out="",i=0,state=null;
 while(i<s.length){
  if(state==="comment"){if(s[i]==="\n"){out+="\n";state=null;}else out+=" ";i++;continue;}
  if(state){
   if(s.startsWith(state,i)){out+=" ".repeat(state.length);i+=state.length;state=null;continue;}
   if(s[i]==="\\"&&i+1<s.length){out+=" "+(s[i+1]==="\n"?"\n":" ");i+=2;continue;}
   out+=s[i]==="\n"?"\n":" ";i++;continue;
  }
  if(s[i]==="#"){out+=" ";i++;state="comment";continue;}
  if(s[i]==="'"||s[i]==='"'){state=s.startsWith(s[i].repeat(3),i)?s[i].repeat(3):s[i];out+=" ".repeat(state.length);i+=state.length;continue;}
  out+=s[i++];
 }
 if(state&&state!=="comment")throw Error("unterminated Python string");
 return out;
}
