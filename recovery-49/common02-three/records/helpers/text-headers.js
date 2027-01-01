return function(raw){
let out="",i=0,depth=0,line=false,string=false;
while(i<raw.length){
 const two=raw.slice(i,i+2),c=raw[i];
 if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";i++;continue;}
 if(depth){if(two==="/-"){depth++;out+="  ";i+=2;}else if(two==="-/"){depth--;out+="  ";i+=2;}else{out+=c==="\n"?"\n":" ";i++;}continue;}
 if(string){if(c==="\\"){out+="  ";i+=2;}else{if(c==='"')string=false;out+=c==="\n"?"\n":" ";i++;}continue;}
 if(two==="--"){line=true;out+="  ";i+=2;continue;}if(two==="/-"){depth=1;out+="  ";i+=2;continue;}if(c==='"'){string=true;out+=" ";i++;continue;}out+=c;i++;
}
if(depth||string)throw Error("UNFINISHED_LEXICAL_REGION");
const starts=[...out.matchAll(/^(?:(private|protected|noncomputable|unsafe) )?(def|theorem|lemma|abbrev|structure|inductive|class|instance)\s+([^\s({:]+)/gm)],declarations=[];
for(let k=0;k<starts.length;k++){const m=starts[k],start=m.index,end=starts[k+1]?.index??out.length,part=out.slice(start,end);let at=part.indexOf(":=");const branch=part.search(/\n[ \t]+\|/);if(at<0||(branch>=0&&branch<at))at=branch;if(at<0)throw Error("DECL_HEADER:"+m[3]);declarations.push({kind:m[2],name:m[3],private:m[1]==="private",header:raw.slice(start,start+at)});}
return{declarations,imports:out.split("\n").filter(x=>/^import /.test(x)),options:out.split("\n").filter(x=>/^set_option /.test(x)),namespaces:out.split("\n").filter(x=>/^(?:namespace|end)(?: |$)/.test(x))};
};