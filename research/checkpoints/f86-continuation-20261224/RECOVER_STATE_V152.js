function recover(previousText, receiptsText) {
  const state = JSON.parse(previousText);
  state.current_checkpoint_version = 152;
  state.latest_v152 = JSON.parse(receiptsText);
  return JSON.stringify(state, null, 2) + "\n";
}
