// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

package lib_pkg;

  typedef class base_component;

  virtual class object_wrapper;
    pure virtual function string get_type_name();
    virtual function base_component create_component(string name);
      return null;
    endfunction
  endclass

  class base_component;
    string m_name;
    function new(string name);
      m_name = name;
    endfunction
    virtual function string get_type_name();
      return "base_component";
    endfunction
    virtual function object_wrapper get_object_type();
      return null;
    endfunction
    virtual function string report_phase();
      return {"[", m_name, "] base_component::report_phase"};
    endfunction
  endclass

  class factory;
    local static factory m_inst;
    object_wrapper m_types[string];
    static function factory get();
      if (m_inst == null) m_inst = new();
      return m_inst;
    endfunction
    function void register(object_wrapper w);
      m_types[w.get_type_name()] = w;
    endfunction
    function base_component create_by_name(string type_name, string name);
      if (!m_types.exists(type_name)) return null;
      return m_types[type_name].create_component(name);
    endfunction
  endclass

  class component_registry #(
      type T = base_component,
      string Tname = "<unknown>"
  ) extends object_wrapper;
    typedef component_registry #(T, Tname) this_type;
    local static this_type me = get();
    static function this_type get();
      if (me == null) begin
        me = new();
        factory::get().register(me);
      end
      return me;
    endfunction
    virtual function string get_type_name();
      return Tname;
    endfunction
    virtual function base_component create_component(string name);
      automatic T obj;
      obj = new(name);
      return obj;
    endfunction
  endclass

  class abstract_component_registry #(
      type T = base_component,
      string Tname = "<unknown>"
  ) extends object_wrapper;
    typedef abstract_component_registry #(T, Tname) this_type;
    local static this_type me = get();
    static function this_type get();
      if (me == null) begin
        me = new();
        factory::get().register(me);
      end
      return me;
    endfunction
    virtual function string get_type_name();
      return Tname;
    endfunction
    // create_component inherited: an abstract type cannot be created
  endclass

  virtual class lib_test extends base_component;
    typedef abstract_component_registry #(lib_test, "lib_test") type_id;
    static function type_id get_type();
      return type_id::get();
    endfunction
    virtual function object_wrapper get_object_type();
      return type_id::get();
    endfunction
    static function string type_name();
      return "lib_test";
    endfunction
    virtual function string get_type_name();
      return "lib_test";
    endfunction
    virtual function string report_phase();
      return {"[", m_name, "] lib_test::report_phase"};
    endfunction
    function new(string name);
      super.new(name);
    endfunction
  endclass

  // Returns "" if the type cannot be created
  function string run_test(string type_name);
    automatic base_component c;
    c = factory::get().create_by_name(type_name, "test_top");
    if (c == null) return "";
    return {c.get_object_type().get_type_name(), " ", c.report_phase()};
  endfunction

endpackage
