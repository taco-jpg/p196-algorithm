function recover(previousText, receiptsText) {
  const state = JSON.parse(previousText);
  state.current_checkpoint_version = 146;
  state.latest_v146 = JSON.parse(receiptsText);
  return JSON.stringify(state, null, 2) + "\n";
}
