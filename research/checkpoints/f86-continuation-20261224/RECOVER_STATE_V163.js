function recoverV163(previous,current){if(previous.current_checkpoint_version!==162||current.current_checkpoint_version!==163)throw Error("Wrong versions");return JSON.stringify({...previous,current_checkpoint_version:163,version:163,latest_v163:current},null,2)+"\n";}

