module json_c3_bench;

import json_c3;
import std::collections::list;
import std::collections::maybe;
import std::core::dstring;
import std::time;
import std::time::datetime;

struct BenchSmallItem
{
	long id;
	String name;
	bool active;
	double score;
	DateTime created_at;
}

struct BenchCatalogItem
{
	long id;
	String title;
	Maybe{String} subtitle;
	double price;
	bool available;
	DateTime updated_at;
}

struct BenchCatalogPage
{
	long page;
	long total_count;
	List{BenchCatalogItem} items;
}

ulong bench_sink @local;

BenchSmallItem small_item @local;
String small_item_json @local;
BenchCatalogPage catalog_page @local;
String catalog_page_json @local;
String nested_json @local;

fn void setup_json_benchmarks() @init
{
	set_benchmark_module_warmup_iterations("json_c3_bench", 5);
	set_benchmark_module_max_iterations("json_c3_bench", 10000);
	set_benchmark_func_iterations("json_c3_bench::to_json_small_struct", 50000);
	set_benchmark_func_iterations("json_c3_bench::from_json_small_struct", 50000);
	set_benchmark_func_iterations("json_c3_bench::to_json_list_50_items", 5000);
	set_benchmark_func_iterations("json_c3_bench::from_json_list_50_items", 5000);
	set_benchmark_func_iterations("json_c3_bench::canonicalize_nested_document", 10000);
	set_benchmark_func_iterations("json_c3_bench::parse_rfc3339_timestamp", 100000);

	small_item = {
		.id = 42,
		.name = "Catalog Starter Kit",
		.active = true,
		.score = 98.75,
		.created_at = datetime::from_time((Time)1709209845123456),
	};
	small_item_json = "{\"id\":42,\"name\":\"Catalog Starter Kit\",\"active\":true,\"score\":98.75,\"created_at\":\"2024-02-29T12:30:45.123456Z\"}";

	catalog_page.page = 1;
	catalog_page.total_count = 50;
	catalog_page.items.init(mem, 50);
	for (int idx = 0; idx < 50; idx++)
	{
		Maybe{String} sub = {};
		if (idx % 2 == 0)
		{
			sub.set("Includes \"fast\" shipping\nand warranty");
		}
		catalog_page.items.push({
			.id = (long)(idx + 1),
			.title = "Modular Hardware Component",
			.subtitle = sub,
			.price = 19.95 + (double)idx * 1.25,
			.available = (idx % 3) != 0,
			.updated_at = datetime::from_time((Time)(1709209845123456 + (long)idx * 1000000)),
		});
	}

	@pool()
	{
		String encoded_page = json_c3::to_json{BenchCatalogPage}(&catalog_page);
		catalog_page_json = encoded_page.copy(mem);
	};

	nested_json = "{\"z_meta\":{\"version\":2,\"trace_id\":\"abc-123\"},\"payload\":{\"zebra\":\"end\",\"alpha\":123,\"middle\":[true,false,null,\"escaped\\nline\",{\"nested_b\":2,\"nested_a\":1}]},\"a_status\":\"ok\"}";
}

fn void to_json_small_struct() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		String encoded = json_c3::to_json{BenchSmallItem}(&small_item);
		acc += encoded.len;
	};
	@volatile_store(bench_sink, acc);
}

fn void from_json_small_struct() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		if (try decoded = json_c3::from_json{BenchSmallItem}(small_item_json))
		{
			acc += (ulong)decoded.id + decoded.name.len;
		}
	};
	@volatile_store(bench_sink, acc);
}

fn void to_json_list_50_items() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		String encoded = json_c3::to_json{BenchCatalogPage}(&catalog_page);
		acc += encoded.len;
	};
	@volatile_store(bench_sink, acc);
}

fn void from_json_list_50_items() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		if (try decoded = json_c3::from_json{BenchCatalogPage}(catalog_page_json))
		{
			acc += (ulong)decoded.total_count + (ulong)decoded.items.len();
		}
	};
	@volatile_store(bench_sink, acc);
}

fn void canonicalize_nested_document() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		if (try canonical = json_c3::canonicalize(tmem, nested_json))
		{
			acc += canonical.len;
		}
	};
	@volatile_store(bench_sink, acc);
}

fn void parse_rfc3339_timestamp() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		if (try dt = json_c3::read_the_date_time_from_the_stamp_text("2026-11-28T09:31:57.904995Z"))
		{
			acc += (ulong)dt.time;
		}
	};
	@volatile_store(bench_sink, acc);
}
